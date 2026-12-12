'use strict'
const center = (17 * 19 * 23) ** 2
const buttons = Array.from(document.querySelectorAll('[data-offset]'))
const meters = Array.from(document.querySelectorAll('[data-prime]'))
const message = document.getElementById('status')

function exponent(value, prime) {
  let count = 0
  while (value % prime === 0) {
    value /= prime
    count++
  }
  return count
}

function render() {
  const chosen = buttons.filter(button => button.getAttribute('aria-pressed') === 'true')
  const missing = []
  for (const meter of meters) {
    const prime = Number(meter.dataset.prime)
    const copies = chosen.reduce((sum, button) =>
      sum + exponent(center + Number(button.dataset.offset), prime), 0)
    const cells = Array.from({length: 4}, (_, index) => {
      const cell = document.createElement('span')
      if (index < copies) cell.classList.add('filled')
      return cell
    })
    meter.querySelector('.bar').replaceChildren(...cells)
    meter.querySelector('.count').textContent = copies + '/4'
    if (copies < 4) missing.push((4 - copies) + ' × ' + prime)
  }
  const size = chosen.length + (chosen.length === 1 ? ' entry' : ' entries')
  message.classList.toggle('missing', missing.length > 0)
  message.textContent = size + ' selected. ' + (missing.length
    ? 'Still needed — ' + missing.join(', ') + '.'
    : 'All twelve prime factors are covered.')
}

for (const button of buttons) {
  const position = center + Number(button.dataset.offset)
  button.title = position.toLocaleString('en-US')
  button.setAttribute('aria-label', 'Offset ' + button.textContent + ', entry ' + button.title)
  button.addEventListener('click', () => {
    button.setAttribute('aria-pressed', String(button.getAttribute('aria-pressed') !== 'true'))
    render()
  })
}
document.getElementById('reset').addEventListener('click', () => {
  for (const button of buttons) button.setAttribute('aria-pressed', 'true')
  render()
})
render()
