module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic
public import RU8.BallArithmetic

@[expose] public section

/-! Private RU8 arithmetic bridge, independent of Roth–Ridout.
A.V.Blinkova, RUDN University. Source includes no assumptions about an unbuilt dependency. -/
namespace RU8.EisensteinRoute
open Polynomial

theorem single_factor_in_factorial {e p : ℕ} (hp : p.Prime) (hpe : p ≤ e)
    (hlt : e < 2 * p) : e.factorial.factorization p = 1 := by
  have p2 := hp.two_le
  have hlog : Nat.log p e < 2 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).2 (by
    calc e < 2*p := hlt
         _ ≤ p^2 := by nlinarith)
  rw [Nat.factorization_factorial hp hlog]
  have hi : Finset.Ico 1 2 = ({1}:Finset ℕ) := by decide
  rw [hi]
  simp only [Finset.sum_singleton, pow_one]
  apply Nat.le_antisymm
  · have := (Nat.div_lt_iff_lt_mul hp.pos).2 hlt
    omega
  · exact (Nat.le_div_iff_mul_le hp.pos).2 (by simpa using hpe)

theorem odd_bertrand_witness {e : ℕ} (he : 3 ≤ e) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ e ∧ e < 2*p := by
  by_cases h3 : e = 3
  · subst e; exact ⟨3, by decide, by decide, by decide, by decide⟩
  obtain ⟨p,hp,lop,hip⟩ := Nat.exists_prime_lt_and_le_two_mul (e/2) (by omega)
  exact ⟨p,hp,by omega,by omega,by omega⟩

theorem residue_constant_has_single_prime {e : ℕ} (he : 3 ≤ e) (r : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ (e.factorial * 2^r).factorization p = 1 := by
  obtain ⟨p,hp,odd,pe,elt⟩ := odd_bertrand_witness he
  refine ⟨p,hp,odd,?_⟩
  have hnot : ¬ p ∣ 2^r := fun h => (Nat.not_le_of_lt odd)
    (Nat.le_of_dvd (by decide : 0<2) (hp.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul e.factorial_ne_zero (by positivity), Finsupp.add_apply,
     single_factor_in_factorial hp pe elt, Nat.factorization_eq_zero_of_not_dvd hnot, Nat.add_zero]

theorem irreducible_binomial_of_valuation_one {p d m : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hd : d ≠ 0) (hv : m.factorization p = 1) :
    Irreducible (((X : ℤ[X])^d - C (m:ℤ)).map (Int.castRingHom ℚ)) := by
  let f : ℤ[X] := X^d-C (m:ℤ)
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  have primeZ : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hI : I.IsPrime := (Ideal.span_singleton_prime primeZ.ne_zero).mpr primeZ
  have monic : f.Monic := monic_X_pow_sub_C _ hd
  have deg : f.natDegree = d := natDegree_X_pow_sub_C (m:ℤ)
  have pd : p ∣ m := by
    have H := (hp.pow_dvd_iff_le_factorization hm (k:=1)).2 (by omega)
    simpa using H
  have pnd : ¬p^2 ∣ m := fun h => (by omega : ¬2 ≤ m.factorization p)
    ((hp.pow_dvd_iff_le_factorization hm).1 h)
  have hE : f.IsEisensteinAt I := monic.isEisensteinAt_of_mem_of_notMem hI.ne_top
    (by
      intro i hi
      rw [deg] at hi
      change ((X : ℤ[X])^d-C (m:ℤ)).coeff i ∈ Ideal.span {(p:ℤ)}
      rw [Ideal.mem_span_singleton]
      by_cases h : i=0
      · subst i
        simpa [coeff_X_pow, hd, Ne.symm hd] using (show (p:ℤ) ∣ (m:ℤ) by exact_mod_cast pd)
      · simp [coeff_X_pow, Nat.ne_of_lt hi, h])
    (by
      change ((X : ℤ[X])^d-C (m:ℤ)).coeff 0 ∉ (Ideal.span {(p:ℤ)})^2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simpa [coeff_X_pow, hd, Ne.symm hd] using (show ¬(p:ℤ)^2 ∣ (m:ℤ) by exact_mod_cast pnd))
  exact (monic.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
    (hE.irreducible hI monic.isPrimitive (by omega))

theorem all_large_error_residue_polynomials_irreducible {e : ℕ} (he : 3 ≤ e) (r : ℕ) :
    Irreducible (((X : ℤ[X])^e - C ((e.factorial * 2^r : ℕ):ℤ)).map (Int.castRingHom ℚ)) := by
  obtain ⟨p,hp,-,hfact⟩ := residue_constant_has_single_prime he r
  exact irreducible_binomial_of_valuation_one hp (by positivity) (by omega) hfact

theorem two_errors_even_class_irreducible :
    Irreducible (((X : ℤ[X])^2-C (2:ℤ)).map (Int.castRingHom ℚ)) := by
  apply irreducible_binomial_of_valuation_one (p:=2) (m:=2) (by decide) (by decide) (by decide)
  exact Nat.prime_two.factorization_self

theorem eight_ball_two (n : ℕ) : 8 * RU8.ball n 2 = (2*n+1)^2+7 := by
  induction n with
  | zero => rw [RU8.ball_zero_steps]; decide
  | succ n ih =>
    rw [RU8.ball_pascal n 1]
    have b : RU8.ball n 1 = 1+n := by
      rw [RU8.ball_succ_budget n 0, RU8.ball_zero_budget]; simp
    rw [b]
    nlinarith only [ih]

theorem two_errors_odd_class_impossible {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    RU8.ball n 2 ≠ 2 ^ (2*l+1) := by
  intro h
  let x := 2*n+1
  let y := 4*2^l
  have eq : x^2 + 7 = y^2 := by
    change (2*n+1)^2 + 7 = (4*2^l)^2
    rw [← eight_ball_two n, h, pow_add, Nat.mul_comm 2 l, pow_mul]
    ring
  have xy : x < y := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have sep := Nat.pow_le_pow_left (show x+1 ≤ y by omega) 2
  have xlarge : 5 ≤ x := by dsimp [x]; omega
  nlinarith only [eq, sep, xlarge]

#print axioms two_errors_even_class_irreducible
#print axioms eight_ball_two
#print axioms two_errors_odd_class_impossible
#print axioms single_factor_in_factorial
#print axioms odd_bertrand_witness
#print axioms residue_constant_has_single_prime
#print axioms irreducible_binomial_of_valuation_one
#print axioms all_large_error_residue_polynomials_irreducible
end RU8.EisensteinRoute
