#!/bin/sh
# Check the published proof and the supplemental statements in one fresh build.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/../../lean" "$tmp/lean"
cp "$here/Check708.lean" "$here/Check708.txt" "$tmp/lean/audit/"
# The standard build runs in its own disposable Lake workspace.
cat >>"$tmp/lean/check.sh" <<'CHECK'
audit Check708 Check708.txt noExactTen verifyPrices verifyLaw verifyBoth \
    Root.short_intervals Root.rough_quotients Root.unrestricted \
    Root.uniform_saving Root.eventual_saving
echo 'The supplemental statement and dependency checks also match.'
CHECK
sh "$tmp/lean/check.sh"
