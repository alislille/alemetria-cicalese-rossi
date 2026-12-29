module

public import Bridge

@[expose] public section
/- This module checks the client of the external interface without implementing or assuming it.
The pinned source constant is not imported here. The argument H remains visible. -/
namespace RU8.Interface
open Polynomial Real UniqueFactorizationMonoid

/-- Literal shape of the pinned upstream theorem. T and length are parameters, not axioms. -/
def PinnedShape (T : ℕ → ℕ → ℕ) (len : ℤ[X] → ℝ) : Prop :=
  ∀ {f : ℤ[X]} {a b : ℕ} {r : ℚ}, 2 ≤ f.natDegree → ∀ t : ℕ, ∀ {α y : ℝ},
    Irreducible (f.map (Int.castRingHom ℚ)) → aeval α f = 0 →
    a ∈ Set.Ioc 0 (max r.num.natAbs r.den) →
    (a : ℤ) ∣ r.num → b ∣ r.den → r.den ≤ y →
    T f.natDegree t * (1 + log (len f) + log (radical (a * b) : ℕ)) ≤ log y →
    a * b * y ^ (-2 - 1 / (t + 1) : ℝ) < |α - r|

theorem source_of_pinned_shape {T len} (H : PinnedShape T len) :
    RU8.BinomialReduction.SourceContract (fun e => (T e 1 : ℝ)) len := by
  intro e m θ q he hi hz hlarge
  let f := RU8.BinomialRoots.f e m
  have hd : 2 ≤ f.natDegree := by simpa only [f,RU8.BinomialRoots.deg] using he
  have mem : (1:ℕ) ∈ Set.Ioc 0 (max q.num.natAbs q.den) := ⟨by decide, (Nat.succ_le_of_lt q.pos).trans (le_max_right _ _)⟩
  have h := H (f:=f) (r:=q) (a:=1) (b:=q.den) (y:=(q.den:ℝ)) hd 1 hi hz mem
    (one_dvd _) (dvd_refl _) (le_refl _)
    (by simpa only [one_mul,f,RU8.BinomialRoots.deg] using hlarge)
  simpa using h

theorem game_of_pinned_shape {T len} (H : PinnedShape T len) : RU8.Statement :=
  RU8.BinomialReduction.game_of_source (source_of_pinned_shape H)

#print axioms source_of_pinned_shape
#print axioms game_of_pinned_shape
end RU8.Interface
