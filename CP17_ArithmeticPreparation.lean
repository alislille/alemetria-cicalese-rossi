module

public import RU8.GlobalConstruction

@[expose] public section

namespace RU8.ArithmeticPreparation

/-- Integer numerators of the binomial polynomial evaluations after multiplying by e!. -/
def clearedBallValue (n e : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (e+1), (e.factorial / i.factorial) * n.descFactorial i

theorem factorial_mul_ball (n e : ℕ) :
    e.factorial * RU8.ball n e = clearedBallValue n e := by
  unfold RU8.ball clearedBallValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ e := by
    have := Finset.mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hle)]

/-- A common bound is obtained from the finite set of residue classes of the exponent. -/
theorem eventual_nonpower_of_residues (e : ℕ) (he : 0 < e)
    (h : ∀ r : Fin e, ∃ N : ℕ, ∀ n ≥ N, ∀ l : ℕ,
      RU8.ball n e ≠ 2 ^ (e*l+(r:ℕ))) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ, RU8.ball n e ≠ 2^a := by
  classical
  choose B hB using h
  refine ⟨∑ j : Fin e, B j, ?_⟩
  intro n hn a
  let r : Fin e := ⟨a%e, Nat.mod_lt _ he⟩
  have hle : B r ≤ ∑ j : Fin e, B j :=
    Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have ha : e*(a / e)+(r:ℕ) = a := by
    change e*(a/e)+(a%e) = a
    rw [Nat.add_comm, Nat.mod_add_div]
  simpa only [ha] using hB r n (hle.trans hn) (a/e)

/-- Deduction from residue-class certificates, not an unconditional solution. -/
theorem game_of_residue_certificates
    (h : ∀ e : ℕ, 2 ≤ e → ∀ r : Fin e, ∃ N : ℕ, ∀ n ≥ N, ∀ l : ℕ,
      RU8.ball n e ≠ 2 ^ (e*l+(r:ℕ))) : RU8.Statement := by
  apply RU8.all_e_of_eventual_nonpower
  intro e he
  exact eventual_nonpower_of_residues e (by omega) (h e he)

#print axioms factorial_mul_ball
#print axioms eventual_nonpower_of_residues
#print axioms game_of_residue_certificates
end RU8.ArithmeticPreparation
