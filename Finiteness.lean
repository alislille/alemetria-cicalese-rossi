module

public import Mathlib
public import CenteredBall
public import EisensteinRoute
public import RU8.GlobalConstruction

@[expose] public section

namespace RU8.DyadicFiniteness
open Polynomial UniqueFactorizationMonoid

/-- This is the only external-contract predicate of the compactness step. -/
def DyadicLower (a : ℝ) : Prop := ∃ D : ℕ, ∀ q : ℚ,
  radical q.den ≤ 2 → D ≤ q.den → Real.sqrt q.den < |a-(q:ℝ)| * (q.den:ℝ)^2

theorem finite_window (a R : ℝ) (hR : 0 ≤ R) (D : ℕ) :
    {q : ℚ | q.den ≤ D ∧ |a-(q:ℝ)| ≤ R}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((|a|+R)*(D:ℝ))
  have pairs : (Set.Icc (-(N:ℤ)) N ×ˢ Set.Iic D).Finite := Set.toFinite _
  refine (pairs.image fun x ↦ (x.1 / x.2 : ℚ)).subset ?_
  rintro q ⟨hd,hnear⟩
  have hh : |(q:ℝ)| ≤ |a|+R := by grind
  have hn : |(q.num:ℝ)| ≤ N := calc
    _ = |(q:ℝ)| *q.den := by simp [Rat.cast_def,abs_div]
    _ ≤ (|a|+R)*(D:ℝ) := mul_le_mul hh (by exact_mod_cast hd) (by positivity) (by positivity)
    _ ≤ _ := hN
  refine ⟨(q.num,q.den),⟨?_,hd⟩,q.num_div_den⟩
  exact abs_le.1 (by exact_mod_cast hn : |q.num| ≤ (N:ℤ))

theorem finite_good {a : ℝ} (h : DyadicLower a) {C : ℝ} (hC : 0 < C) :
    {q : ℚ | radical q.den ≤ 2 ∧ |a-(q:ℝ)| * (q.den:ℝ)^2 ≤ C}.Finite := by
  obtain ⟨D,H⟩ := h
  obtain ⟨B,hB⟩ := exists_nat_ge (C^2)
  apply (finite_window a C hC.le (max D B)).subset
  rintro q ⟨hr,near⟩
  have hpos : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  constructor
  · by_contra! hgt
    have dlarge : D ≤ q.den := by omega
    have bsmall : (B:ℝ) ≤ (q.den:ℝ) := by exact_mod_cast (show B≤q.den by omega)
    have cap : C ≤ Real.sqrt q.den := (Real.le_sqrt (by positivity) (by positivity)).2 (hB.trans bsmall)
    exact (not_lt_of_ge cap) ((H q hr dlarge).trans_le near)
  · calc _ ≤ |a-(q:ℝ)| * (q.den:ℝ)^2 := by
           have hd2 : (1:ℝ) ≤ (q.den:ℝ)^2 := one_le_pow₀ hpos
           nlinarith only [mul_nonneg (abs_nonneg (a-(q:ℝ))) (sub_nonneg.mpr hd2)]
         _ ≤ C := near

theorem eventual_residue {e : ℕ} (he : 2 ≤ e) (r : ℕ) {a : ℝ}
    (ha : 0 < a) (algebra : a^e=((e.factorial*2^r:ℕ):ℝ))
    (irr : Irrational a) (low : DyadicLower a) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ l : ℕ, RU8.ball n e ≠ 2^(e*l+r) := by
  obtain ⟨C,hC,N,hN⟩ := RU8.CenteredBall.scale_approximation he r ha algebra
  let S := {q : ℚ | radical q.den ≤ 2 ∧ |a-(q:ℝ)| * (q.den:ℝ)^2 ≤ 4*C}
  have fin : S.Finite := finite_good low (by positivity)
  let bound (q : ℚ) : ℕ := ⌈C/|a-(q:ℝ)|⌉₊
  obtain ⟨B,hB⟩ := (fin.image bound).bddAbove
  let L : ℕ := 2*(e.factorial*2^r)+1
  refine ⟨max N (max (2*e) (L*B+1)),?_⟩
  intro n hn l H
  have nN : N ≤ n := (le_max_left _ _).trans hn
  have n2 : 2*e ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have nlarge : L*B+1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let q := RU8.CenteredBall.candidate n e l
  let b : ℕ := 2^l
  have bp : 0 < b := Nat.two_pow_pos _
  have br : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast bp
  have D : q.den ≤ 2*b :=
    (Nat.le_of_dvd (by positivity) (RU8.CenteredBall.candidate_den_dvd n e l)).trans_eq (by simp [pow_succ,b,mul_comm])
  have close : |a-(q:ℝ)| * (b:ℝ)^2 ≤ C := by
    simpa [q,b] using hN n nN l H
  have mem : q ∈ S := by
    refine ⟨RU8.CenteredBall.candidate_radical_le_two n e l,?_⟩
    have D' : (q.den:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast D
    calc _ ≤ |a-(q:ℝ)| * (2*(b:ℝ))^2 := by gcongr
         _ = 4*(|a-(q:ℝ)| * (b:ℝ)^2) := by ring
         _ ≤ 4*C := by linarith
  have apart : 0 < |a-(q:ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (irr.ne_rat q))
  have bsmall : (b:ℝ) ≤ C/|a-(q:ℝ)| := by
    rw [le_div_iff₀ apart]
    calc _ = |a-(q:ℝ)| * (b:ℝ) := mul_comm _ _
         _ ≤ |a-(q:ℝ)| * (b:ℝ)^2 := mul_le_mul_of_nonneg_left (by nlinarith only [br, mul_nonneg (by positivity : 0 ≤ (b:ℝ)) (sub_nonneg.mpr br)]) apart.le
         _ ≤ C := close
  have bb : b ≤ bound q := by
    exact_mod_cast bsmall.trans (Nat.le_ceil _)
  have B' : bound q ≤ B := hB ⟨q,mem,rfl⟩
  have ncap : n ≤ L*b := RU8.CenteredBall.input_le_scale (by omega) n2 H
  have := Nat.mul_le_mul_left L (bb.trans B')
  omega

#print axioms finite_window
#print axioms finite_good
#print axioms eventual_residue
end RU8.DyadicFiniteness
