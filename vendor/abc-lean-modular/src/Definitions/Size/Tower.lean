/- Module-system port: this file was modified from abc-lean commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16. Original Apache-2.0 terms and attribution retained; see vendor/abc-lean-modular/PORTING.md. -/
module

public import Mathlib

@[expose] public section

/-!
# Towers of twos

Some explicit constants are iterated exponentials. `Growth.tower k x` is a tower of `k` twos with
`x` on top. Faster growth is measured by Mathlib's Ackermann function `ack`.
-/

namespace Growth

/-- The tower `2 ^ 2 ^ ⋯ ^ 2 ^ x` with `k` twos: `tower 0 x = x` and
`tower (k + 1) x = 2 ^ tower k x`. For example, `tower 2 x = 2 ^ 2 ^ x`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ tower k x

end Growth
