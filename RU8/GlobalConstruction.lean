module

public import RU8.FirstPhase

@[expose] public section
namespace RU8

/-- Smaller exponents inflate no more than the full switch exponent, expressed
without division. -/
theorem geometric_prefix_sq {z r t m : ℕ} (hz : 0<z) (ht : t≤r)
    (h : (z+1)^(2*r)≤2*m*z^(2*r)) :
    (z+1)^(2*t)≤2*m*z^(2*t) := by
  let d := 2*(r-t)
  have ex : 2*t+d=2*r := by dsimp [d]; omega
  apply Nat.le_of_mul_le_mul_left (c:=z^d) _ (by positivity)
  calc
    _ ≤ (z+1)^d*(z+1)^(2*t) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
    _ = (z+1)^(2*r) := by rw [←pow_add]; congr 1; omega
    _ ≤ 2*m*z^(2*r) := h
    _ = _ := by rw [←ex,pow_add]; ring

theorem absorb_growth {z t m A : ℕ} (h : (z+1)^(2*t)≤2*m*z^(2*t))
    (hA : 2*A^2≤m) : A*(z+1)^t≤m*z^t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  calc
    (A*(z+1)^t)^2 = A^2*(z+1)^(2*t) := by rw [mul_pow,←pow_mul,Nat.mul_comm t 2]
    _ ≤ A^2*(2*m*z^(2*t)) := Nat.mul_le_mul_left _ h
    _ = (2*A^2)*(m*z^(2*t)) := by ring
    _ ≤ m*(m*z^(2*t)) := Nat.mul_le_mul_right _ hA
    _ = (m*z^t)^2 := by rw [mul_pow,←pow_mul]; ring_nf

/-- Numerically certified two-phase transfer. m*S ≤ c *2^R encodes the gain in
the potential at the scale switch. -/
theorem flow_slack {m z e S t R c D : ℕ} (hm : 0<m) (hz : 2≤z) (ht : t≤R)
    (hs : m*S≤c*2^R) (hg : (D*c)*(z+1)^t≤m*z^t) :
    D*flow z e S t≤2^(R-t)+D*flowK z e := by
  have bd := flow_power_bound e S t hz
  have pw : 2^R=2^t*2^(R-t) := by rw [←pow_add]; congr 1; omega
  have hi : (D*m)*((z+1)^t*S) ≤ m*(2*z)^t*2^(R-t) := by
    calc
      _ = (D*(z+1)^t)*(m*S) := by ring
      _ ≤ (D*(z+1)^t)*(c*2^R) := Nat.mul_le_mul_left _ hs
      _ = ((D*c)*(z+1)^t)*2^R := by ring
      _ ≤ (m*z^t)*2^R := Nat.mul_le_mul_right _ hg
      _ = _ := by rw [pw,mul_pow]; ring
  apply Nat.le_of_mul_le_mul_left (c:=m*(2*z)^t) _ (by positivity)
  calc
    _ = (D*m)*((2*z)^t*flow z e S t) := by ring
    _ ≤ (D*m)*((z+1)^t*S+(2*z)^t*flowK z e) := Nat.mul_le_mul_left _ bd
    _ = (D*m)*((z+1)^t*S)+(D*m)*((2*z)^t*flowK z e) := by ring
    _ ≤ (m*(2*z)^t*2^(R-t))+(D*m)*((2*z)^t*flowK z e) := Nat.add_le_add_right hi _
    _ = _ := by ring


/-- The order-independent sparse phase reaches the bounded endgame. This theorem
does not assume a winning continuation: the endgame is supplied by its proven
threshold (or, equivalently, by a uniform bound for all eligible end states). -/
theorem secondary_phase {m e z R r C : ℕ} (hm : 0<m) (hz : 2≤z) (hzm : z≤m)
    (hr : 1≤r) (hrR : r≤R) (hg : (z+1)^(2*R)≤2*m*z^(2*R))
    (hterminal : 2*((2^r)*(z*C))^2≤m)
    (hsparse : ∀ k, r<k → k≤R → let D := 256*((e+1)*k^e)
        2*(D*(z*C))^2≤m ∧ D*flowK z e≤2^k)
    (hend : ∀ s : State m, budgetBound e s → activeCount s≤((flowK z e+1:ℕ):ℤ) →
      2^r ≤ 2*weight r s → weight r s≤2^r → ∃ tr : Tree m 2 r, Wins tr s)
    (s : State m) (hs : budgetBound e s) (hlo : 2^R≤2*weight R s)
    (hhi : weight R s≤2^R) (hpot : potential m s ≤ C*2^R) :
    ∃ tr : Tree m 2 R, Wins tr s := by
  let S := potential z s
  let u (k : ℕ) : ℤ := flow z e S (R-k)
  have init : m*S≤(z*C)*2^R := by
    calc
      _ ≤ z*potential m s := rescale_potential hzm s
      _ ≤ z*(C*2^R) := Nat.mul_le_mul_left _ hpot
      _ = _ := by ring
  have slack (k D : ℕ) (hk : k≤R) (hd : 2*(D*(z*C))^2≤m) :
      D*flow z e S (R-k) ≤ 2^k+D*flowK z e := by
    have hh := geometric_prefix_sq (by omega : 0<z) (Nat.sub_le R k) hg
    have g := absorb_growth hh hd
    have ans := flow_slack (R:=R) (e:=e) hm hz (Nat.sub_le R k) init g
    rwa [show R-(R-k)=k by omega] at ans
  apply exact_prefix (e:=e) (s:=s) (z:=z) hr (by omega) hrR u
  · intro j hj hjR
    let L := (e+1)*(j+1)^e
    obtain ⟨hd,hk⟩ := hsparse (j+1) (by omega) (by omega)
    have hd' : 2*((256*L)*(z*C))^2≤m := hd
    have hk' : (256*L)*flowK z e≤2^(j+1) := hk
    have f := slack (j+1) (256*L) (by omega) hd'
    have hsmall : (128*L)*flow z e S (R-(j+1)) ≤ 2^(j+1) := by
      have eq : (256*L)*flow z e S (R-(j+1)) = 2*((128*L)*flow z e S (R-(j+1))) := by ring
      rw [eq] at f
      omega
    have apos : 1≤flowK z e := by change 1≤4*(z^e+1); omega
    have hcap : 128*L≤2^(j+1) := by
      have aa := Nat.mul_le_mul_left (256*L) apos
      simp only [Nat.mul_one] at aa
      omega
    have fs := (flow_succ_bounds z e S (R-(j+1)) (by omega)).1
    have ix : R-j = R-(j+1)+1 := by omega
    refine ⟨?_,hcap,?_⟩
    · dsimp [u,L] at *
      exact_mod_cast hsmall
    · dsimp [u]; rw [ix]; exact_mod_cast fs
  · intro v hv vl vh vu
    have f := slack r (2^r) hrR hterminal
    have fb : flow z e S (R-r) ≤ flowK z e+1 := by
      apply Nat.le_of_mul_le_mul_left (c:=2^r) _ (by positivity)
      simpa only [Nat.mul_add,Nat.mul_one,Nat.add_comm] using f
    apply hend v hv _ vl vh
    exact (activeCount_le_potential (s:=v) (by omega : 1≤z)).trans (vu.trans (by dsimp [u]; exact_mod_cast fb))
  · exact hs
  · exact hlo
  · exact hhi
  · simp [u,S,flow]


/-- For every fixed e, eventual strictness of the sphere bound is the only
remaining hypothesis. Every threshold in the three-phase interval construction
is discharged, uniformly in m, without any strategy or certificate as input. -/
theorem eventual_perfect_of_strict {e : ℕ} (he : 0<e)
    (arith : ∃ N : ℕ, ∀ m≥N, weight (qMin m e) (root m e)<2^(qMin m e)) :
    EventualPerfect e 2 := by
  let d := 2*e+2
  let z := 4*d
  let C := 8*(3^e*e.factorial)+8
  let c := z*C
  let K := flowK z e
  let J := 256*(e+1)*d^e*c
  obtain ⟨N,hN⟩ := arith
  obtain ⟨V,hV⟩ := eventual_crossing_controls e he
  obtain ⟨B,hB⟩ := eventual_bounded_endgame e (K+1)
  obtain ⟨P,hP⟩ := eventual_monomial (256*(e+1)*K) e
  let r := B+P+1
  obtain ⟨L,hL⟩ := eventual_log_monomial (2*J^2) (2*e)
  apply (eventual_iff_qMin e 2).2
  refine ⟨N+V+L+2^r+z+2*(2^r*c)^2+d+1,?_⟩
  intro m hm
  have ppos : 0<(2:ℕ)^r := by positivity
  let q := qMin m e
  let R := crossing m e
  have hmpos : 0<m := by omega
  have hm' : 2*e+2≤m := by change d≤m; omega
  have hz : 2≤z := by dsimp [z,d]; omega
  have hzm : z≤m := by omega
  have qmin := qMin_is_min m e
  have hmql := m_lt_qMin hmpos he
  have strict := hN m (by omega)
  obtain ⟨hR,hrq,hscale⟩ := hV m (by omega)
  have gr : (z+1)^(2*R)≤2*m*z^(2*R) := geometric_crossing (e:=e) hmpos
  have hr : 1≤r := by dsimp [r]; omega
  have hrR : r≤R := by
    have rr : 2^r≤m := by omega
    have lr := (Nat.le_log2 (by omega : m≠0)).2 rr
    dsimp [R,crossing]
    have big := Nat.mul_le_mul_left (m.log2+1) (show 1≤2*e+2 by omega)
    simp only [Nat.mul_one] at big
    omega
  have hend (s : State m) (hs : budgetBound e s) (ha : activeCount s≤((K+1:ℕ):ℤ))
      (lo : 2^r≤2*weight r s) (hi : weight r s≤2^r) :
      ∃ tr : Tree m 2 r, Wins tr s := hB (by dsimp [r]; omega) s hs ha lo hi
  have sparse (k : ℕ) (hk : r<k) (hkR : k≤R) :
      2*((256*((e+1)*k^e))*c)^2≤m ∧ (256*((e+1)*k^e))*K≤2^k := by
    have c0 := hP k (by dsimp [r] at hk; omega)
    have c1 := hL m (by omega)
    have hbase : (256*((e+1)*k^e))*c ≤ J*(m.log2+1)^e := by
      calc
        _ ≤ (256*((e+1)*R^e))*c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkR e)))
        _ = _ := by dsimp [J,R,crossing,d]; rw [mul_pow]; ring
    constructor
    · calc
        _ ≤ 2*(J*(m.log2+1)^e)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 2)
        _ = (2*J^2)*(m.log2+1)^(2*e) := by rw [mul_pow,←pow_mul,Nat.mul_comm e 2]; ring
        _ ≤ m := c1
    · calc
        _ = (256*(e+1)*K)*k^e := by ring
        _ ≤ _ := c0
  apply first_phase (R:=R) hm' he qmin hmql hR hrq strict hscale
  intro s hs lo hi pot
  apply secondary_phase (r:=r) (z:=z) (C:=C) hmpos hz hzm hr hrR gr _ sparse hend s hs lo hi pot
  change 2*(2^r*c)^2≤m
  omega

/-- All-e game theorem reduced to a pure one-variable arithmetic finiteness
statement for each Hamming-ball polynomial. No number-theoretic axiom is added. -/
theorem all_e_of_eventual_nonpower
    (arith : ∀ e : ℕ, 2≤e → ∃ N : ℕ, ∀ n≥N, ∀ a : ℕ, ball n e≠2^a) :
    Statement := by
  intro e he
  apply eventual_perfect_of_strict (by omega : 0<e)
  obtain ⟨N,hN⟩ := arith e he
  refine ⟨N,?_⟩
  intro m hm
  let q := qMin m e
  have mq : m≤q := m_le_qMin m e
  have qs := (qMin_is_min m e).1
  rw [weight_root]
  apply lt_of_le_of_ne qs
  intro eq
  have power : (2:ℕ)^q=2^m*2^(q-m) := by rw [←pow_add]; congr 1; omega
  change 2^m*ball q e=2^q at eq
  rw [power] at eq
  exact hN q (by omega) (q-m) (Nat.eq_of_mul_eq_mul_left (by positivity) eq)

end RU8
