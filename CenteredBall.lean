module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.Tactic
public import RU8.BallArithmetic

@[expose] public section

namespace RU8.CenteredBall
open Polynomial Asymptotics
noncomputable section

def falling : ℕ → ℤ[X]
  | 0 => 1
  | i+1 => falling i * (X-C (i:ℤ))

def volume : ℕ → ℤ[X]
  | 0 => 1
  | e+1 => C ((e:ℤ)+1)*volume e + falling (e+1)

theorem falling_shape (i : ℕ) :
    (falling i).Monic ∧ (falling i).natDegree=i := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    rw [falling]
    refine ⟨ih.1.mul (monic_X_sub_C _),?_⟩
    rw [natDegree_mul ih.1.ne_zero (X_sub_C_ne_zero _),ih.2,natDegree_X_sub_C]

theorem falling_next (i : ℕ) :
    2*(falling i).nextCoeff= -(i:ℤ)*((i:ℤ)-1) := by
  induction i with
  | zero => simp [falling, nextCoeff]
  | succ i ih =>
    rw [falling, (falling_shape i).1.nextCoeff_mul (monic_X_sub_C _),nextCoeff_X_sub_C]
    push_cast
    linarith

theorem volume_shape (e : ℕ) : (volume e).Monic ∧ (volume e).natDegree=e := by
  induction e with
  | zero => simp [volume]
  | succ e ih =>
    obtain ⟨hm,hd⟩ := falling_shape (e+1)
    have hlt : (C ((e:ℤ)+1)*volume e).natDegree < (falling (e+1)).natDegree := by
      calc _ ≤ (volume e).natDegree := natDegree_C_mul_le _ _
           _ < _ := by omega
    rw [volume]
    exact ⟨(by
      change Polynomial.leadingCoeff (C ((e:ℤ)+1)*volume e + falling (e+1))=1
      rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), hm.leadingCoeff]),
      (natDegree_add_eq_right_of_natDegree_lt hlt).trans hd⟩

theorem volume_next {e : ℕ} (he : 0 < e) :
    2*(volume e).nextCoeff=(e:ℤ)*(3-(e:ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  have f := falling_shape (k+1)
  have v := volume_shape k
  have v' := volume_shape (k+1)
  have cf : (falling (k+1)).coeff k = (falling (k+1)).nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by omega), f.2]; simp
  have cv : (volume k).coeff k = 1 := by simpa only [v.2] using v.1.coeff_natDegree
  rw [nextCoeff_of_natDegree_pos (by omega : 0<(volume (k+1)).natDegree),
    v'.2, Nat.add_sub_cancel, volume, coeff_add, coeff_C_mul, cv, cf]
  have hx := falling_next (k+1)
  push_cast at hx ⊢
  linarith

theorem falling_eval {n i : ℕ} (hi : i ≤ n) :
    (falling i).eval (n:ℤ) = (n.descFactorial i : ℕ) := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    rw [falling, eval_mul, eval_sub, eval_X,eval_C, ih (by omega),
      Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega)]
    ring

theorem volume_eval {n e : ℕ} (he : e ≤ n) :
    (volume e).eval (n:ℤ) = ((e.factorial * RU8.ball n e : ℕ):ℤ) := by
  induction e with
  | zero => simp [volume, RU8.ball_zero_budget]
  | succ e ih =>
    rw [volume,eval_add,eval_mul,eval_C,ih (by omega),falling_eval he,
      Nat.descFactorial_eq_factorial_mul_choose, RU8.ball_succ_budget, Nat.factorial_succ]
    push_cast
    ring

def shift (e : ℕ) : ℝ := (3-(e:ℝ))/2

def defect (e : ℕ) : ℝ[X] :=
  (volume e).map (Int.castRingHom ℝ) - (X+C (shift e))^e

theorem degree_drop {e : ℕ} (he : 2 ≤ e) : (defect e).natDegree ≤ e-2 := by
  let f := (volume e).map (Int.castRingHom ℝ)
  let g : ℝ[X] := (X+C (shift e))^e
  have v := volume_shape e
  have fm : f.Monic := v.1.map _
  have fd : f.natDegree=e := (natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int _).trans v.2
  have gm : g.Monic := (monic_X_add_C _).pow _
  have gd : g.natDegree=e := by simp [g, natDegree_pow]
  have fn : f.nextCoeff = (e:ℝ)*shift e := by
    change ((volume e).map (Int.castRingHom ℝ)).nextCoeff = _
    rw [nextCoeff_map (Int.castRingHom ℝ).injective_int]
    have hn : (2:ℝ)*((volume e).nextCoeff:ℝ) = (e:ℝ)*(3-(e:ℝ)) := by
      exact_mod_cast volume_next (e:=e) (by omega)
    dsimp [shift]
    change ((volume e).nextCoeff:ℝ) = _
    linarith
  have gn : g.nextCoeff = (e:ℝ)*shift e := by
    rw [show g=(X+C (shift e))^e by rfl,(monic_X_add_C _).nextCoeff_pow, nextCoeff_X_add_C, nsmul_eq_mul]
  have hs : f.nextCoeff=g.nextCoeff := fn.trans gn.symm
  have hfn : f.coeff (e-1)=f.nextCoeff := by rw [nextCoeff_of_natDegree_pos (by omega),fd]
  have hgn : g.coeff (e-1)=g.nextCoeff := by rw [nextCoeff_of_natDegree_pos (by omega),gd]
  have hfE : f.coeff e=1 := fd ▸ fm.coeff_natDegree
  have hgE : g.coeff e=1 := gd ▸ gm.coeff_natDegree
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  change (f-g).coeff k=0
  rw [coeff_sub]
  rcases (show k=e-1 ∨ k=e ∨ e<k by omega) with rfl | rfl | hl
  · rw [hfn,hgn,hs,sub_self]
  · rw [hfE,hgE,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree<k),coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree<k),sub_zero]

theorem defect_growth {e : ℕ} (he : 2 ≤ e) :
    (defect e).eval =O[Filter.atTop] (fun n : ℝ => n^(e-2)) := by
  have hD : (defect e).degree ≤ ((X:ℝ[X])^(e-2)).degree := by
    rw [degree_X_pow]
    exact degree_le_of_natDegree_le (degree_drop he)
  simpa only [eval_pow,eval_X] using (Polynomial.isBigO_atTop_of_degree_le _ _ hD)

/-- The coefficient shift involves only the prime two in its denominator. -/
def candidate (n e l : ℕ) : ℚ :=
  ((2*(n:ℤ)+3-(e:ℤ):ℤ):ℚ)/(((2:ℕ)^(l+1):ℕ):ℚ)

theorem candidate_real (n e l : ℕ) :
    ((candidate n e l : ℚ):ℝ) = ((n:ℝ)+shift e)/(2:ℝ)^l := by
  dsimp [candidate,shift]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem candidate_den_dvd (n e l : ℕ) : (candidate n e l).den ∣ 2^(l+1) := by
  let z : ℤ := 2*(n:ℤ)+3-(e:ℤ)
  let d : ℕ := 2^(l+1)
  have eq : candidate n e l=Rat.divInt z (d:ℤ) := by
    rw [Rat.divInt_eq_div]; simp [candidate,z,d]
  change (candidate n e l).den ∣ d
  rw [eq]
  exact_mod_cast Rat.den_dvd z (d:ℤ)

theorem candidate_radical_le_two (n e l : ℕ) :
    UniqueFactorizationMonoid.radical (candidate n e l).den ≤ 2 := by
  obtain ⟨k,-,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (candidate_den_dvd n e l)
  rw [hk]
  by_cases z : k=0
  · simp [z]
  · rw [UniqueFactorizationMonoid.radical_pow_of_prime (Nat.prime_iff.mp Nat.prime_two) z]
    simp

/-- A direct bound on n in terms of the dyadic scale in a hypothetical equality. -/
theorem input_le_scale {n e l r : ℕ} (he : 0 < e) (hn : 2*e ≤ n)
    (h : RU8.ball n e = 2^(e*l+r)) :
    n ≤ (2*(e.factorial*2^r)+1)*2^l := by
  let A := e.factorial*2^r
  let b := 2^l
  have hb : 1 ≤ b := Nat.one_le_two_pow
  have bh : n.choose e ≤ RU8.ball n e :=
    Finset.single_le_sum (f:=fun i => n.choose i) (fun _ _ => Nat.zero_le _)
      (by simp : e ∈ Finset.range (e+1))
  have eq : e.factorial*RU8.ball n e = A*b^e := by
    rw [h,pow_add,Nat.mul_comm e l,pow_mul]; dsimp [A,b]; ring
  have hpow : (n/2)^e ≤ (A*b)^e := calc
    _ ≤ e.factorial*(2*(n/2)).choose e := RU8.choose_lower_at_double (by omega)
    _ ≤ e.factorial*n.choose e := Nat.mul_le_mul_left _
      (Nat.choose_le_choose e (by omega))
    _ ≤ e.factorial*RU8.ball n e := Nat.mul_le_mul_left _ bh
    _ = A*b^e := eq
    _ ≤ A^e*b^e := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) A)
    _ = _ := (mul_pow _ _ _).symm
  have hfloor : n/2 ≤ A*b := by
    by_contra! h'
    exact (Nat.not_lt_of_ge hpow) (Nat.pow_lt_pow_left h' (by omega))
  change n ≤ (2*A+1)*b
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

theorem pow_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    |x-y| * y^k ≤ |x^(k+1)-y^(k+1)| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))]
    have h' := mul_nonneg hx (sub_nonneg.mpr (pow_le_pow_left₀ hx h k))
    simp only [pow_succ]; nlinarith only [h']
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))]
    have h' := mul_nonneg hx (sub_nonneg.mpr (pow_le_pow_left₀ hy h k))
    simp only [pow_succ]; nlinarith only [h']

theorem scaled_gap {z a b n K L : ℝ} (k : ℕ) (hz : 0 ≤ z)
    (ha : 0 < a) (hb : 0 < b) (hn : 0 ≤ n) (hK : 0 ≤ K) (hnL : n ≤ L*b)
    (hgap : |z^(k+2)-(a*b)^(k+2)| ≤ K*n^k) :
    |a-z/b| * b^2 ≤ K*L^k/a^(k+1) := by
  have H := (pow_gap z (a*b) hz (mul_nonneg ha.le hb.le) (k+1)).trans hgap
  have H' : (|z-a*b| * b * a^(k+1))*(b^k) ≤ (K*L^k)*(b^k) := calc
    _ = |z-a*b| * (a*b)^(k+1) := by rw [mul_pow,pow_succ b]; ring
    _ ≤ K*n^k := H
    _ ≤ K*(L*b)^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hnL k) hK
    _ = _ := by ring
  have H'' := (mul_le_mul_iff_left₀ (pow_pos hb k)).mp H'
  have eq : |a-z/b| = |z-a*b| / b := by
    rw [show a-z/b=(a*b-z)/b by field_simp, abs_div, abs_of_pos hb, abs_sub_comm]
  rw [eq, le_div_iff₀ (pow_pos ha _)]
  calc _ = |z-a*b| * b * a^(k+1) := by field_simp
       _ ≤ _ := H'' 

theorem scale_approximation {e : ℕ} (he : 2 ≤ e) (r : ℕ) {a : ℝ} (ha : 0 < a)
    (hroot : a^e = ((e.factorial*2^r:ℕ):ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ l : ℕ, RU8.ball n e=2^(e*l+r) →
      |a-(candidate n e l:ℝ)| * ((2:ℝ)^l)^2 ≤ C := by
  obtain ⟨k, rfl⟩ : ∃ k, e=k+2 := ⟨e-2, by omega⟩
  let e := k+2
  obtain ⟨K,hK,HB⟩ := (defect_growth he).exists_pos
  let L : ℕ := 2*(e.factorial*2^r)+1
  have HL : 0 < L := by dsimp [L]; omega
  have HN : ∀ᶠ n : ℕ in Filter.atTop, |(defect e).eval (n:ℝ)| ≤ K*(n:ℝ)^k := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually HB.bound] with n h
    simpa [e,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^k)] using h
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 HN
  refine ⟨K*(L:ℝ)^k/a^(k+1),by positivity,max M (2*e),?_⟩
  intro n hn l h
  have h2 : 2*e ≤ n := (le_max_right _ _).trans hn
  have hen : e ≤ n := by omega
  have nm : M ≤ n := (le_max_left _ _).trans hn
  have hL : (n:ℝ) ≤ (L:ℝ)*(2:ℝ)^l := by
    exact_mod_cast input_le_scale (by omega : 0<e) h2 h
  have hz : 0 ≤ (n:ℝ)+shift e := by
    have LEn : (e:ℝ) ≤ (n:ℝ) := by exact_mod_cast hen
    dsimp [shift]; linarith
  have val : ((volume e).map (Int.castRingHom ℝ)).eval (n:ℝ)=(a*(2:ℝ)^l)^e := by
    change ((volume e).map (Int.castRingHom ℝ)).eval ((Int.castRingHom ℝ) (n:ℤ))=_
    rw [eval_map_apply,volume_eval hen,h,mul_pow, hroot]
    change ((e.factorial*2^(e*l+r):ℕ):ℝ) = ((e.factorial*2^r:ℕ):ℝ)*((2:ℝ)^l)^e
    rw [pow_add,Nat.mul_comm e l,pow_mul]
    push_cast
    ring
  have hg : |((n:ℝ)+shift e)^e - (a*2^l)^e| ≤ K*(n:ℝ)^k := by
    have hh := hM n nm
    rw [defect,eval_sub,eval_pow,eval_add,eval_X,eval_C,val,abs_sub_comm] at hh
    exact hh
  rw [candidate_real]
  exact scaled_gap k hz ha (by positivity) (by positivity) hK.le hL hg

#print axioms scale_approximation
#print axioms scaled_gap
#print axioms input_le_scale
#print axioms pow_gap
#print axioms candidate_real
#print axioms candidate_den_dvd
#print axioms candidate_radical_le_two
#print axioms degree_drop
#print axioms defect_growth
#print axioms falling_shape
#print axioms falling_next
#print axioms volume_shape
#print axioms volume_next
#print axioms falling_eval
#print axioms volume_eval
end
end RU8.CenteredBall
