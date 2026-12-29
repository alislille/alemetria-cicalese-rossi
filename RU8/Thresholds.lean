module

public import RU8.GlobalPhases

@[expose] public section

namespace RU8

/-- Uniform in the original line length and its order: every sufficiently deep
state with at most H active lie-budgets and legal total weight admits an actual
two-interval winning tree. All threshold bounds in the terminal phase are
discharged; R depends on e and H only. -/
theorem eventual_bounded_endgame (e H : ℕ) :
    ∃ R : ℕ, ∀ {m r : ℕ}, R≤r → ∀ s : State m, budgetBound e s →
      activeCount s≤(H:ℕ) → 2^r≤2*weight r s → weight r s≤2^r →
      ∃ tr : Tree m 2 r, Wins tr s := by
  obtain ⟨K,hK⟩ := eventual_monomial (128*(e+1)*(H+1)) e
  refine ⟨K+e*H+1,?_⟩
  intro m r hr s hs ha hlo hhi
  have mass : budgetMass s ≤ ((e*H:ℕ):ℤ) := by
    push_cast
    exact (budgetMass_le s hs).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  apply finish_sparse (t:=e*H) s (H:ℤ) hs ha mass (by omega) hlo hhi
  intro k hk hk'
  have hkK : K≤k := by omega
  have hc := hK k hkK
  have eq : 128*(e+1)*(H+1)*k^e = 128*((e+1)*k^e)*(H+1) := by ring
  rw [eq] at hc
  constructor
  · have u : 128*((e+1)*k^e)*H ≤ 2^k :=
      (Nat.mul_le_mul_left _ (Nat.le_succ H)).trans hc
    exact_mod_cast u
  · calc
      128*((e+1)*k^e) = 128*((e+1)*k^e)*1 := by simp
      _ ≤ 128*((e+1)*k^e)*(H+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2^k := hc

/-- The extra optimal depth is bracketed explicitly by the ball at q and the
previous ball at q-1. Upper bound on the growth of the number of excess
transcripts, used when choosing where to switch the splitter. -/
theorem excess_window {m e q : ℕ} (hmq : m≤q) (hq : IsQMin m e (q+1)) :
    ball (q+1) e ≤ 2^(q+1-m) ∧ 2^(q+1-m) < 2*ball q e := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hmq
  have hprev := hq.2 (m+a) (by omega)
  have hc := hq.1
  have sub : m+a+1-m = a+1 := by omega
  rw [sub]
  rw [pow_add] at hprev
  rw [show m+a+1=m+(a+1) by omega,pow_add] at hc
  constructor
  · exact Nat.le_of_mul_le_mul_left hc (by positivity)
  · have prev := Nat.lt_of_mul_lt_mul_left hprev
    rw [pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left prev (by decide : 0<2)

theorem eventual_excess_upper (e : ℕ) (he : 0<e) :
    ∃ M : ℕ, ∀ m≥M, 2^(qMin m e-m) ≤ (2*(e+1)*2^e)*m^e := by
  obtain ⟨A,hA⟩ := eventual_qMin_le_double e
  refine ⟨A+1,?_⟩
  intro m hm
  have hp := m_lt_qMin (m:=m) (by omega) he
  have hdouble := hA m (by omega)
  generalize hq : qMin m e = q at *
  have hmin := qMin_is_min m e
  rw [hq] at hmin
  cases q with
  | zero => omega
  | succ q =>
    have ex := (excess_window (by omega : m≤q) hmin).2.le
    have hu := ball_upper (e:=e) (by omega : 1≤q)
    calc
      _ ≤ 2*ball q e := ex
      _ ≤ 2*((e+1)*q^e) := Nat.mul_le_mul_left 2 hu
      _ ≤ 2*((e+1)*(2*m)^e) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e))
      _ = _ := by rw [mul_pow]; ring


/-- Any fixed polynomial in the bit length is eventually smaller than m itself. -/
theorem eventual_log_monomial (C k : ℕ) :
    ∃ M : ℕ, ∀ m≥M, C*(m.log2+1)^k≤m := by
  obtain ⟨N,hN⟩ := eventual_monomial (C*2^k) k
  refine ⟨2^(N+1),?_⟩
  intro m hm
  have hmpos : 0 < m := (by positivity : 0<2^(N+1)).trans_le hm
  have hL : N+1≤m.log2 := (Nat.le_log2 (by omega)).2 hm
  have hpow := hN m.log2 (by omega)
  calc
    _ ≤ C*(2*m.log2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
    _ = (C*2^k)*m.log2^k := by rw [mul_pow]; ring
    _ ≤ 2^m.log2 := hpow
    _ ≤ m := Nat.log2_self_le (by omega)

/-- Concrete transition depth (within a constant in the exponent convention).
It is linear in bit length, not linear in the original depth. -/
def crossing (m e : ℕ) : ℕ := (m.log2+1)*(2*e+2)

theorem eventual_crossing_controls (e : ℕ) (he : 0<e) :
    ∃ M : ℕ, ∀ m≥M, 1≤crossing m e ∧ crossing m e≤qMin m e ∧
      2*(qMin m e)^e*2^(qMin m e - m) ≤ 2^(crossing m e) := by
  obtain ⟨N,hN⟩ := eventual_excess_upper e he
  obtain ⟨L,hL⟩ := eventual_log_monomial (2*e+2) 1
  obtain ⟨D,hD⟩ := eventual_qMin_le_double e
  let c := 2*2^e*(2*(e+1)*2^e)
  refine ⟨N+L+D+c+1,?_⟩
  intro m hm
  have hlog := hL m (by omega)
  simp only [pow_one] at hlog
  have hdouble := hD m (by omega)
  have hexc := hN m (by omega)
  have hr : crossing m e≤m := by simpa [crossing,Nat.mul_comm] using hlog
  have h1 : 1≤crossing m e := by change 0<(m.log2+1)*(2*e+2); positivity
  refine ⟨h1,hr.trans (m_le_qMin m e),?_⟩
  let b := 2^(m.log2+1)
  have hmb : m≤b := Nat.lt_log2_self.le
  have hcm : c≤m^2 := by
    have hm1 : 1≤m := by omega
    calc
      c ≤ m := by omega
      _ = m*1 := by simp
      _ ≤ m*m := Nat.mul_le_mul_left m hm1
      _ = _ := by ring
  calc
    _ ≤ 2*(2*m)^e*((2*(e+1)*2^e)*m^e) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdouble e)) hexc
    _ = c*m^(2*e) := by dsimp [c]; rw [mul_pow,show 2*e=e+e by omega,pow_add]; ring
    _ ≤ m^2*m^(2*e) := Nat.mul_le_mul_right _ hcm
    _ = m^(2*e+2) := by rw [pow_add]; ring
    _ ≤ b^(2*e+2) := Nat.pow_le_pow_left hmb _
    _ = 2^(crossing m e) := by simp [crossing,b,pow_mul]

/-- Initial excess upper bound pays for every step's imbalance when starting
at optimal depth and stopping at crossing. -/
theorem crossing_pays {m q R e : ℕ} (hm : m≤q) (hr : R≤q)
    (h : 2*q^e*2^(q-m)≤2^R) :
    2*q^e*2^(q-R)≤2^m := by
  apply Nat.le_of_mul_le_mul_left (c:=2^R) _ (by positivity)
  have h1 : 2^R*2^(q-R)=2^q := by rw [←pow_add]; congr 1; omega
  have h2 : 2^m*2^(q-m)=2^q := by rw [←pow_add]; congr 1; omega
  calc
    _ = (2*q^e)*2^q := by rw [←h1]; ring
    _ = 2^m*(2*q^e*2^(q-m)) := by rw [←h2]; ring
    _ ≤ 2^m*2^R := Nat.mul_le_mul_left _ h
    _ = _ := Nat.mul_comm _ _



/-- Bernoulli's elementary reciprocal majorant avoids exp and all real casts. -/
theorem geometric_guard (z k : ℕ) (hk : k≤z) :
    (z-k)*(z+1)^k ≤ z^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    have hstep : (z-(k+1))*(z+1) ≤ (z-k)*z := by
      have u : z-k=(z-(k+1))+1 := by omega
      rw [u]
      have v : z-(k+1)≤z := Nat.sub_le _ _
      nlinarith
    calc
      _ = ((z-(k+1))*(z+1))*(z+1)^k := by rw [pow_succ]; ring
      _ ≤ ((z-k)*z)*(z+1)^k := Nat.mul_le_mul_right _ hstep
      _ = ((z-k)*(z+1)^k)*z := by ring
      _ ≤ z^(k+1)*z := Nat.mul_le_mul_right z h
      _ = _ := (pow_succ z (k+1)).symm

theorem geometric_half {z k : ℕ} (hz : 0<z) (hk : 2*k≤z) :
    (z+1)^k ≤ 2*z^k := by
  apply Nat.le_of_mul_le_mul_left (c:=z) _ hz
  have guard := geometric_guard z k (by omega)
  calc
    _ ≤ (2*(z-k))*(z+1)^k := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((z-k)*(z+1)^k) := by ring
    _ ≤ 2*z^(k+1) := Nat.mul_le_mul_left 2 guard
    _ = z*(2*z^k) := by rw [pow_succ]; ring

/-- Uniform constant in (1+1/z)^k for k≤z, without irrational constants. -/
theorem geometric_full {z k : ℕ} (hz : 0<z) (hk : k≤z) :
    (z+1)^k ≤ 8*z^k := by
  let l := k/2
  have hl : 2*l≤z := by dsimp [l]; omega
  have hhalf := geometric_half hz hl
  have hh : (z+1)^(2*l) ≤ 4*z^(2*l) := by
    have h2 := Nat.pow_le_pow_left hhalf 2
    simpa [Nat.mul_comm 2 l,pow_mul,mul_pow] using h2
  by_cases he : k=2*l
  · rw [he]
    exact hh.trans (Nat.mul_le_mul_right _ (by decide : 4≤8))
  · have ho : k=2*l+1 := by dsimp [l] at *; omega
    rw [ho,pow_succ,pow_succ]
    calc
      _ ≤ (4*z^(2*l))*(2*z) := Nat.mul_le_mul hh (by omega)
      _ = _ := by ring

/-- At the log-depth switch, the squared inflation of the fixed secondary scale
is at most twice m. This integer estimate replaces a real square root. -/
theorem geometric_crossing {m e : ℕ} (hm : 0<m) :
    let d := 2*e+2
    let z := 4*d
    (z+1)^(2*crossing m e) ≤ 2*m*z^(2*crossing m e) := by
  let d := 2*e+2
  let z := 4*d
  change (z+1)^(2*crossing m e) ≤ 2*m*z^(2*crossing m e)
  have hz : 0<z := by dsimp [z,d]; positivity
  have half := geometric_half (z:=z) (k:=2*d) hz (by dsimp [z]; omega)
  have hp := Nat.pow_le_pow_left half (m.log2+1)
  have id : 2*crossing m e=(2*d)*(m.log2+1) := by unfold crossing d; ring
  have hm' := Nat.log2_self_le (by omega : m≠0)
  rw [id,pow_mul (z+1) (2*d) (m.log2+1),pow_mul z (2*d) (m.log2+1)]
  calc
    _ ≤ (2*z^(2*d))^(m.log2+1) := hp
    _ = (2^m.log2*2)*(z^(2*d))^(m.log2+1) := by rw [mul_pow,pow_succ (2:ℕ)]
    _ ≤ (2*m)*(z^(2*d))^(m.log2+1) := Nat.mul_le_mul_right _ (by omega)


/-- The lower sphere estimate absorbs the initial potential at the switching
depth; it is uniform in q whenever the minimum-volume inequality is satisfied. -/
theorem power_le_ball {m e q : ℕ} (hm : 2*e+2≤m) (hq : m≤q) :
    m^e ≤ (3^e*e.factorial)*ball q e := by
  let a := m/2
  have ha : e≤a := by dsimp [a]; omega
  have hm3 : m≤3*a := by dsimp [a]; omega
  have h2 : 2*a≤q := by dsimp [a]; omega
  have hch : q.choose e ≤ ball q e := by
    unfold ball
    exact Finset.single_le_sum (f:=fun i=>q.choose i) (fun i _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  calc
    m^e ≤ (3*a)^e := Nat.pow_le_pow_left hm3 _
    _ = 3^e*a^e := by rw [mul_pow]
    _ ≤ 3^e*(e.factorial*(2*a).choose e) := Nat.mul_le_mul_left _ (choose_lower_at_double ha)
    _ ≤ 3^e*(e.factorial*ball q e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.choose_le_choose e h2).trans hch))
    _ = _ := by ring

end RU8
