module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import EisensteinRoute

@[expose] public section
namespace RU8.BinomialRoots
open Polynomial
noncomputable def f (e m : ℕ) : ℤ[X] := X^e-C (m:ℤ)

theorem deg (e m : ℕ) : (f e m).natDegree = e := by
  simpa only [f] using natDegree_X_pow_sub_C (n:=e) (m:ℤ)

theorem irr_real {e m : ℕ} (he : 2 ≤ e)
    (hi : Irreducible ((f e m).map (Int.castRingHom ℚ))) {α : ℝ} (hα : α^e=(m:ℝ)) :
    Irrational α := by
  rintro ⟨q,rfl⟩
  have hq : q^e=(m:ℚ) := by exact_mod_cast hα
  have d : ((f e m).map (Int.castRingHom ℚ)).natDegree = e :=
    ((f e m).natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int).trans (deg e m)
  apply hi.not_isRoot_of_natDegree_ne_one (by omega) (x:=q)
  simp [Polynomial.IsRoot,f,hq]

theorem root_exists {e m : ℕ} (he : 2 ≤ e) (hm : 0 < m) :
    ∃ α : ℝ, 0 < α ∧ α^e=(m:ℝ) ∧ aeval α (f e m)=0 := by
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hep : (e:ℝ) ≠ 0 := by exact_mod_cast (show e≠0 by omega)
  let α : ℝ := (m:ℝ)^(1/(e:ℝ))
  have pos : 0<α := Real.rpow_pos_of_pos hmp _
  have eq : α^e=(m:ℝ) := by
    change ((m:ℝ)^(1/(e:ℝ)))^e=(m:ℝ)
    rw [←Real.rpow_natCast,←Real.rpow_mul hmp.le]
    simp [hep]
  exact ⟨α,pos,eq,by simp [f,eq]⟩

#print axioms deg
#print axioms irr_real
#print axioms root_exists
end RU8.BinomialRoots
