module

public import Finiteness
public import BinomialRoots
public import CP17_ArithmeticPreparation

@[expose] public section

namespace RU8.BinomialReduction
open Real Polynomial UniqueFactorizationMonoid
open RU8.BinomialRoots RU8.DyadicFiniteness

/-- Only the source specialization at t=1, numerator part 1 and full denominator;
    no assertion that an unbuilt external module has been certified. -/
def SourceContract (T : ℕ → ℝ) (len : ℤ[X] → ℝ) : Prop :=
  ∀ (e m : ℕ) (α : ℝ) (q : ℚ), 2 ≤ e →
    Irreducible ((f e m).map (Int.castRingHom ℚ)) → aeval α (f e m)=0 →
    T e * (1 + log (len (f e m)) + log (radical q.den : ℕ)) ≤ log (q.den : ℝ) →
    (q.den : ℝ) * (q.den : ℝ) ^ (-2 - 1 / ((1:ℝ) + 1)) < |α - (q:ℝ)|

theorem dyadic_lower_of_source {T len} (h : SourceContract T len) {e m : ℕ}
    (he : 2 ≤ e) {α : ℝ} (hi : Irreducible ((f e m).map (Int.castRingHom ℚ)))
    (ha : aeval α (f e m)=0) : DyadicLower α := by
  let t (j : ℕ) := T e * (1+log (len (f e m))+log (j:ℝ))
  let M := max (t 0) (max (t 1) (t 2))
  obtain ⟨D,hD⟩ := exists_nat_ge (exp M)
  refine ⟨D,?_⟩
  intro q hrad hq
  have tcap : t (radical q.den) ≤ M := by
    rcases (show radical q.den=0 ∨ radical q.den=1 ∨ radical q.den=2 by omega) with z|o|w
    · rw [z]; exact le_max_left _ _
    · rw [o]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [w]; exact (le_max_right _ _).trans (le_max_right _ _)
  have ex : exp M ≤ (q.den:ℝ) := hD.trans (by exact_mod_cast hq)
  have cap : M ≤ log (q.den:ℝ) := by simpa only [Real.log_exp] using Real.log_le_log (exp_pos _) ex
  have near := h e m α q he hi ha (tcap.trans cap)
  have dp : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  have ident : ((q.den:ℝ) * (q.den:ℝ)^(-2 - 1/((1:ℝ)+1))) * (q.den:ℝ)^2 = Real.sqrt q.den := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q.den:ℝ) 2]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (q.den:ℝ)]
    rw [←Real.rpow_add dp, ←Real.rpow_add dp]
    norm_num
  rw [←ident]
  exact mul_lt_mul_of_pos_right near (by positivity)

theorem game_of_source {T len} (h : SourceContract T len) : RU8.Statement := by
  apply RU8.ArithmeticPreparation.game_of_residue_certificates
  intro e he r
  by_cases odd : e=2 ∧ (r:ℕ)=1
  · rcases odd with ⟨rfl,hr⟩
    exact ⟨2,fun n hn l => by simpa only [hr] using RU8.EisensteinRoute.two_errors_odd_class_impossible hn l⟩
  let m := e.factorial*2^(r:ℕ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hi : Irreducible ((f e m).map (Int.castRingHom ℚ)) := by
    by_cases htwo : e=2
    · subst e
      have hr := r.isLt
      have rz : (r:ℕ)=0 := by omega
      simpa [f,m,rz] using RU8.EisensteinRoute.two_errors_even_class_irreducible
    · exact RU8.EisensteinRoute.all_large_error_residue_polynomials_irreducible (by omega) r
  obtain ⟨α,pos,alg,root⟩ := root_exists he hm
  exact eventual_residue he r pos alg (irr_real he hi alg) (dyadic_lower_of_source h he hi root)

#print axioms dyadic_lower_of_source
#print axioms game_of_source
end RU8.BinomialReduction
