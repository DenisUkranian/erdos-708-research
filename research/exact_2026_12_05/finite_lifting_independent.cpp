// Independent finite two-site lifting checker for Erdos problem 708.
// Compile: c++ -O2 -std=c++17 finite_lifting_independent.cpp -o lift
// Usage: ./lift BASE_N BASE_BOUND LAST_N
// Each successful row proves an implication from the preceding size's bound.
// Columns: n, hard lengths, resolved by valuation, mandatory repair, pool
// exhaustion, case split, and the total number of binary split nodes.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdio>
#include <set>
#include <string_view>
#include <utility>
#include <vector>

using std::array;
using std::set;
using std::vector;
using Factorization = vector<std::pair<int, int>>;

struct Arithmetic {
  vector<vector<int>> divisors; // All divisors greater than one.
  vector<int> primes, omega, largest_prime;
  vector<Factorization> factors;

  explicit Arithmetic(int limit)
      : divisors(limit), omega(limit), largest_prime(limit), factors(limit) {
    vector<int> smallest_prime(limit);
    for (int value = 2; value < limit; ++value) {
      if (smallest_prime[value] == 0) {
        primes.push_back(value);
        for (int j = value; j < limit; j += value)
          if (smallest_prime[j] == 0)
            smallest_prime[j] = value;
      }
      for (int remaining = value; remaining > 1;) {
        int prime = smallest_prime[remaining], exponent = 0;
        while (remaining % prime == 0) {
          ++exponent;
          remaining /= prime;
        }
        factors[value].emplace_back(prime, exponent);
        omega[value] += exponent;     // Count prime factors with multiplicity.
        largest_prime[value] = prime; // Ordered by increasing prime.
      }
      for (int j = value; j < limit; j += value)
        divisors[j].push_back(value);
    }
  }

  // Guaranteed fresh divisors pay the residual within two slots.
  bool easy_row(int residual, int length, int budget) const {
    if (omega[residual] <= 2)
      return true;
    for (int divisor : divisors[residual]) {
      int quotient = residual / divisor;
      if (divisor <= length / (budget - 1) &&
          (omega[quotient] <= 1 || quotient <= length / budget))
        return true;
    }
    return false;
  }
};

int valuation(int value, int prime) {
  int exponent = 0;
  while (value % prime == 0) {
    ++exponent;
    value /= prime;
  }
  return exponent;
}

int factorial_valuation(int value, int prime) {
  int exponent = 0;
  while (value >= prime) {
    value /= prime;
    exponent += value;
  }
  return exponent;
}

enum Outcome {
  valuation_cover,
  mandatory_repair,
  too_few_rows,
  split,
  unresolved
};

struct LengthCheck {
  const Arithmetic &arith;
  int n, length, budget;
  long long &split_nodes;

  // For each prime-power layer count forced rows and fill the remaining
  // slots with optional rows in that layer. The layers of a prime are nested.
  int demand_cap(int prime, const vector<int> &rows,
                 const set<int> &mandatory) const {
    int cap = 0;
    for (int power = prime; power <= length; power *= prime) {
      int fixed = 0, optional = 0;
      for (int row : rows) {
        if (row % power == 0)
          (mandatory.count(row) ? fixed : optional)++;
      }
      cap += fixed + std::min(optional, n - int(mandatory.size()));
      if (power > length / prime)
        break;
    }
    return cap;
  }

  // h sites of greatest p-valuation supply at least sum_j min(h, floor(M/p^j)).
  int valuation_cost(int prime, int demand) const {
    int slots = 0, supplied = 0;
    while (slots <= budget && supplied < demand) {
      ++slots;
      supplied = 0;
      for (int count = length / prime; count > 0; count /= prime)
        supplied += std::min(count, slots);
    }
    return slots;
  }

  // If every interval multiple of d is selected, their product is divisible
  // by d^q * q! for q=floor(M/d). Use only the resulting exponent deficits.
  int residual_after_saturation(int residual, int divisor, int q,
                                const vector<int> &cap) const {
    int reduced = 1;
    for (auto [prime, exponent] : arith.factors[residual]) {
      int paid = q * valuation(divisor, prime) + factorial_valuation(q, prime);
      int missing = std::max(0, cap[prime] - paid);
      for (int i = 0; i < std::min(exponent, missing); ++i)
        reduced *= prime;
    }
    return reduced;
  }

  vector<array<char, 3>> repair_table(const vector<int> &rows,
                                      const vector<int> &cap) const {
    vector<char> needed(length + 1);
    for (int row : rows)
      for (int divisor : arith.divisors[row])
        needed[divisor] = true;
    vector<array<char, 3>> certified(length + 1);
    certified[1].fill(true);
    // Fresh moves lower the slot index. Saturation lowers the residual while
    // preserving the slot index. Both children precede their parent here.
    for (int slots = 0; slots <= 2; ++slots) {
      for (int residual = 2; residual <= length; ++residual) {
        if (!needed[residual])
          continue;
        if (arith.omega[residual] <= slots) {
          certified[residual][slots] = true;
          continue;
        }
        if (slots == 0)
          continue;
        for (int divisor : arith.divisors[residual]) {
          if (!certified[residual / divisor][slots - 1])
            continue;
          int q = length / divisor;
          if (q > budget - slots) {
            certified[residual][slots] = true;
            break;
          }
          int reduced = residual_after_saturation(residual, divisor, q, cap);
          if (reduced < residual && certified[reduced][slots]) {
            certified[residual][slots] = true;
            break;
          }
        }
      }
    }
    return certified;
  }

  // Choose the optional row with highest prime multiplicity. Ties go to
  // the smallest row. This determines search order only.
  int choose_pivot(const vector<int> &rows, const set<int> &mandatory) const {
    int pivot = 0, greatest = -1;
    for (int row : rows) {
      if (mandatory.count(row))
        continue;
      int multiplicity = 0;
      for (auto factor : arith.factors[row])
        multiplicity = std::max(multiplicity, factor.second);
      if (multiplicity > greatest) {
        greatest = multiplicity;
        pivot = row;
      }
    }
    return pivot;
  }

  Outcome analyze(vector<int> rows, set<int> mandatory) {
    while (rows.size() >= size_t(n)) {
      vector<int> cap(budget - 1);
      int total = 0;
      for (int prime : arith.primes) {
        if (prime > budget - 2)
          break;
        cap[prime] = demand_cap(prime, rows, mandatory);
        total += valuation_cost(prime, cap[prime]);
      }
      if (total <= budget)
        return valuation_cover;
      auto certified = repair_table(rows, cap);
      for (int row : mandatory)
        if (certified[row][2])
          return mandatory_repair;
      auto first_removed = std::remove_if(
          rows.begin(), rows.end(), [&](int row) { return certified[row][2]; });
      if (first_removed != rows.end()) {
        rows.erase(first_removed, rows.end());
        continue; // Recompute caps using the smaller pool.
      }
      if (rows.size() == size_t(n) || mandatory.size() == size_t(n))
        return unresolved;
      int pivot = choose_pivot(rows, mandatory);
      vector<int> absent = rows;
      absent.erase(std::find(absent.begin(), absent.end(), pivot));
      ++split_nodes;
      if (analyze(std::move(absent), mandatory) == unresolved)
        return unresolved;
      mandatory.insert(pivot);
      return analyze(std::move(rows), std::move(mandatory)) == unresolved
                 ? unresolved
                 : split;
    }
    return too_few_rows;
  }
};

bool verify_size(const Arithmetic &arith, int n, int budget) {
  array<int, 4> finishes{};
  int hard_lengths = 0;
  long long split_nodes = 0;
  // M<=K takes the whole interval. M>=K^3 and rows with a prime exceeding
  // K-2 have the direct two-slot lift proved in the accompanying argument.
  for (int length = budget + 1; length < budget * budget * budget; ++length) {
    if (arith.largest_prime[length] > budget - 2 ||
        arith.easy_row(length, length, budget))
      continue;
    vector<int> rows;
    for (int row = 2; row <= length; ++row)
      if (arith.largest_prime[row] <= budget - 2 &&
          !arith.easy_row(row, length, budget))
        rows.push_back(row);
    if (rows.size() < size_t(n))
      continue;
    ++hard_lengths;
    LengthCheck check{arith, n, length, budget, split_nodes};
    Outcome outcome = check.analyze(std::move(rows), {length});
    if (outcome == unresolved) {
      std::printf("FAIL %d %d\n", n, length);
      return false;
    }
    ++finishes[outcome];
  }
  std::printf("%d %d %d %d %d %d %lld\n", n, hard_lengths,
              finishes[valuation_cover], finishes[mandatory_repair],
              finishes[too_few_rows], finishes[split], split_nodes);
  std::fflush(stdout);
  return true;
}

bool positive_int(std::string_view text, int &value) {
  auto result = std::from_chars(text.data(), text.data() + text.size(), value);
  return result.ec == std::errc{} && result.ptr == text.data() + text.size() &&
         value > 0;
}

int main(int argc, char **argv) {
  int first, base_bound, last;
  if (argc != 4 || !positive_int(argv[1], first) ||
      !positive_int(argv[2], base_bound) || !positive_int(argv[3], last) ||
      last <= first) {
    std::fputs(
        "Usage: lift BASE_N BASE_BOUND LAST_N, with 0 < BASE_N < LAST_N\n",
        stderr);
    return 2;
  }
  long long largest_budget = base_bound + 2LL * (last - first);
  // The complete divisor tables use O(K^3 log K) memory.
  if (largest_budget > 125) {
    std::fputs(
        "Final budget exceeds this implementation's table limit of 125.\n",
        stderr);
    return 2;
  }
  int limit = int(largest_budget * largest_budget * largest_budget);
  Arithmetic arith(limit);
  for (int n = first; n < last;) {
    ++n;
    base_bound += 2;
    if (!verify_size(arith, n, base_bound))
      return 1;
  }
  return 0;
}
