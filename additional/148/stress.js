// Independent floating-point stress test for the left sign moment.
// This test is diagnostic only. It is not part of the formal proof.
'use strict'
let count = 0, clampLeft = 0, clampRight = 0
const margins = [1, 1]
const moment = (u, v) => .5 - (v - u) * (2 - v - u)
for (const a of [.24, .245, .25, .255, .26])
for (const b of [.74, .745, .75, .755, .76])
for (const c of [0, .125, .25, .333, .5, .625, .75, .875, 1])
for (const d of [-.02, .02]) {
  // The curvature steps at c. Pin the two tested roots by removing a chord.
  const f = t => (1 - Math.max(d, 0)) * t * t / 2 + d * Math.max(t - c, 0) ** 2 / 2
  const slope = (f(b) - f(a)) / (b - a), fa = f(a), ref = moment(a, b)
  for (let exponent = -8; exponent <= 8; exponent += .25)
  for (const sign of [-1, 1]) {
    const w = 10 ** exponent
    const y = t => f(t) - fa - slope * (t - a) + sign * w * (1 - 2.25 * t)
    if (!(y(4 / 9) < 0)) throw new Error('lost interior bracket')
    let l = 0, r = 1
    if (y(0) > 0) {
      let h = 4 / 9
      for (let j = 0; j < 60; j++) {
        const m = .5 * (l + h)
        if (y(m) > 0) l = m
        else h = m
      }
    } else clampLeft++
    if (y(1) > 0) {
      let h = 4 / 9
      for (let j = 0; j < 60; j++) {
        const m = .5 * (r + h)
        if (y(m) > 0) r = m
        else h = m
      }
    } else clampRight++
    const margin = sign * (moment(l, r) - ref) / Math.min(1, w)
    const k = sign === 1 ? 1 : 0
    if (!(margin > 0)) throw new Error(JSON.stringify({ a, b, c, d, w, sign, l, r }))
    margins[k] = Math.min(margins[k], margin)
    count++
  }
}
console.log({ count, clampLeft, clampRight, margins })
