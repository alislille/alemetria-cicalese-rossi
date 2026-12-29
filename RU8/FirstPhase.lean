module

public import RU8.Thresholds

@[expose] public section
namespace RU8

/-- Ceiling majorant for the potential of every branch at time t. Integral
arithmetic avoids hidden precision errors at the change of phase. -/
def flow (z e S : ℕ) : ℕ → ℕ
  | 0 => S
  | t+1 => ((z+1)*flow z e S t)/(2*z) + z^e+1

theorem flow_succ_bounds (z e S t : ℕ) (hz : 1≤z) :
    (z+1)*flow z e S t + 2*z*z^e ≤ 2*z*flow z e S (t+1) ∧
    2*z*flow z e S (t+1) ≤ (z+1)*flow z e S t + 2*z*(z^e+1) := by
  let a := (z+1)*flow z e S t
  let b := 2*z
  have hb : 0<b := by dsimp [b]; omega
  have rem := Nat.div_add_mod a b
  have hr := Nat.mod_lt a hb
  change a+b*z^e≤b*(a/b+z^e+1) ∧ b*(a/b+z^e+1)≤a+b*(z^e+1)
  simp only [Nat.mul_add,Nat.mul_one]
  omega

def flowK (z e : ℕ) := 4*(z^e+1)

theorem flow_power_bound {z : ℕ} (e S t : ℕ) (hz : 2≤z) :
    (2*z)^t*flow z e S t ≤ (z+1)^t*S + (2*z)^t*flowK z e := by
  induction t with
  | zero => simp [flow]
  | succ t ih =>
    have step := (flow_succ_bounds z e S t (by omega)).2
    have decay : (z+1)*flowK z e + (2*z)*(z^e+1) ≤ (2*z)*flowK z e := by
      unfold flowK
      have hh : (4*(z+1)+2*z) ≤ 4*(2*z) := by omega
      simpa only [Nat.add_mul, Nat.mul_assoc,Nat.mul_comm 4 (z+1),Nat.mul_comm 4 (2*z)]
        using Nat.mul_le_mul_right (z^e+1) hh
    calc
      _ = (2*z)^t*(2*z*flow z e S (t+1)) := by rw [pow_succ]; ring
      _ ≤ (2*z)^t*((z+1)*flow z e S t+(2*z)*(z^e+1)) := Nat.mul_le_mul_left _ step
      _ = (z+1)*((2*z)^t*flow z e S t)+(2*z)^t*((2*z)*(z^e+1)) := by ring
      _ ≤ (z+1)*((z+1)^t*S+(2*z)^t*flowK z e)+(2*z)^t*((2*z)*(z^e+1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = (z+1)^(t+1)*S+(2*z)^t*((z+1)*flowK z e+(2*z)*(z^e+1)) := by rw [pow_succ]; ring
      _ ≤ (z+1)^(t+1)*S+(2*z)^t*((2*z)*flowK z e) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ decay) _
      _ = _ := by rw [pow_succ (2*z)]; ring

theorem flow_natural_bound {z : ℕ} (e S t : ℕ) (hz : 2≤z) (ht : t≤z) :
    2^t*flow z e S t ≤ 8*S+2^t*flowK z e := by
  apply Nat.le_of_mul_le_mul_left (c:=z^t) _ (by positivity)
  have h := flow_power_bound e S t hz
  have gr := geometric_full (by omega : 0<z) ht
  calc
    _ = (2*z)^t*flow z e S t := by rw [mul_pow]; ring
    _ ≤ (z+1)^t*S+(2*z)^t*flowK z e := h
    _ ≤ (8*z^t)*S+(2*z)^t*flowK z e := Nat.add_le_add_right (Nat.mul_le_mul_right _ gr) _
    _ = _ := by rw [mul_pow]; ring

/-- Bound on potential at the actual crossing, after the first phase. -/
theorem first_flow_bound {m e q R : ℕ} (hm : 2*e+2≤m) (hq : m≤q)
    (hR : R≤q) (ht : q-R≤m) (hvol : 2^m*ball q e≤2^q)
    (hpay : m^e≤2^R) :
    flow m e (2^m*m^e) (q-R) ≤ (8*(3^e*e.factorial)+8)*2^R := by
  let F := 3^e*e.factorial
  have s0 : 2^m*m^e ≤ F*2^q := by
    calc
      _ ≤ 2^m*(F*ball q e) := Nat.mul_le_mul_left _ (power_le_ball hm hq)
      _ = F*(2^m*ball q e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hvol
  have fk : flowK m e ≤ 8*2^R := by
    unfold flowK
    have hr : 1≤2^R := Nat.one_le_pow _ _ (by omega)
    omega
  have pw : 2^q=2^(q-R)*2^R := by rw [←pow_add]; congr 1; omega
  apply Nat.le_of_mul_le_mul_left (c:=2^(q-R)) _ (by positivity)
  calc
    _ ≤ 8*(2^m*m^e) + 2^(q-R)*flowK m e :=
      flow_natural_bound e _ _ (by omega) ht
    _ ≤ 8*(F*2^q)+2^(q-R)*(8*2^R) := Nat.add_le_add (Nat.mul_le_mul_left _ s0) (Nat.mul_le_mul_left _ fk)
    _ = _ := by change _ = _*((8*F+8)*_); rw [pw]; ring


/-- If the root is not an exact sphere equality, the first phase reaches the
logarithmic switch with valid capacity and a potential bound (8*3^e*e!+8)2^R.
The remaining subgame is a continuation, not a hypothesis of this statement
that a global winning strategy already exists. -/
theorem first_phase {m e q R : ℕ} (hm : 2*e+2≤m) (he : 0<e)
    (hq : IsQMin m e q) (hmq : m<q) (hR : 1≤R) (hrq : R≤q)
    (hstrict : weight q (root m e)<2^q)
    (hscale : 2*q^e*2^(q-m)≤2^R)
    (tail : ∀ s : State m, budgetBound e s →
      2^R≤2*weight R s → weight R s≤2^R →
      potential m s≤(8*(3^e*e.factorial)+8)*2^R →
      ∃ tr : Tree m 2 R, Wins tr s) :
    RootWin m e 2 q := by
  let S := 2^m*m^e
  let A : ℤ := (2*q^e:ℕ)
  let delta (r : ℕ) : ℤ := A*(2^(r-R):ℕ)-A
  let lo (r : ℕ) : ℤ := ((2:ℤ)^(r-1))+delta r
  let hi (r : ℕ) : ℤ := (2:ℤ)^r-delta r
  let u (r : ℕ) : ℤ := flow m e S (q-r)
  have hqp : 0<q := by omega
  have Aq : 1≤2*q^e := by change 0<2*q^e; positivity
  have two : 1≤2^(q-m) := Nat.one_le_pow _ _ (by decide)
  have hpow : 2^(q-m)≤2^R := by
    calc
      _ = 1*2^(q-m) := by simp
      _ ≤ (2*q^e)*2^(q-m) := Nat.mul_le_mul_right _ Aq
      _ ≤ _ := hscale
  have hdiff : q-R≤m := by have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow; omega
  have hpay : m^e≤2^R := by
    have hh := Nat.pow_le_pow_left (Nat.le_of_lt hmq) e
    have jj := Nat.mul_le_mul_left (2*q^e) two
    simp only [Nat.mul_one] at jj
    omega
  have hbudget := crossing_pays hmq.le hrq hscale
  have hdelta : delta q≤(2^m:ℕ) := by
    dsimp [delta,A]
    exact_mod_cast (show (2*q^e:ℤ)*(2^(q-R):ℤ)-(2*q^e:ℤ)≤2^m by
      have hh : (2*(q:ℤ)^e)*(2:ℤ)^(q-R)≤2^m := by exact_mod_cast hbudget
      have pos : 0≤2*(q:ℤ)^e := by positivity
      linarith)
  have hrootlo : 2^(q-1)+2^m ≤ weight q (root m e) := by
    cases q with
    | zero => omega
    | succ q => simpa using root_lower_margin hq (by omega)
  have hroothi := root_upper_margin hmq.le hstrict
  have ds (r : ℕ) (h : R≤r) : delta (r+1) = 2*delta r + A := by
    have eh : r+1-R=(r-R)+1 := by omega
    dsimp [delta]
    rw [eh,pow_succ]
    ring
  have dz : delta R=0 := by simp [delta]
  have bd := first_flow_bound hm hmq.le hrq hdiff hq.1 hpay
  apply approximate_prefix (e:=e) (s:=root m e) (z:=m) hR (by omega) hrq lo hi u
  · intro r hr hr'
    have hpos : 1≤r := by omega
    have hh : 2^r=(2:ℕ)^(r-1)*2 := by rw [←pow_succ]; congr 1; omega
    have Lr := Nat.pow_le_pow_left (Nat.le_of_lt hr') e
    have Li : 2*((r^e:ℕ):ℤ)≤A := by dsimp [A]; exact_mod_cast Nat.mul_le_mul_left 2 Lr
    have Li2 : 2*(r:ℤ)^e≤A := by exact_mod_cast Li
    have inc := ds r hr
    have fs := (flow_succ_bounds m e S (q-(r+1)) (by omega)).1
    have ix : q-r = q-(r+1)+1 := by omega
    refine ⟨?_,?_,?_⟩
    · dsimp [lo]
      have hh' : (2:ℤ)^r=2^(r-1)*2 := by exact_mod_cast hh
      simp only [inc,hh']
      linarith
    · dsimp [hi]
      rw [pow_succ,inc]
      linarith
    · dsimp [u]
      rw [ix]
      exact_mod_cast fs
  · intro s hs hl hh hu
    have p : 2^R=2^(R-1)*2 := by rw [←pow_succ]; congr 1; omega
    dsimp [lo] at hl
    dsimp [hi] at hh
    rw [dz] at hl hh
    have low : 2^(R-1)≤weight R s := by simp only [add_zero] at hl; exact_mod_cast hl
    have upper : weight R s≤2^R := by simp only [sub_zero] at hh; exact_mod_cast hh
    have pot : potential m s ≤ flow m e S (q-R) := by dsimp [u] at hu; exact_mod_cast hu
    apply tail s hs _ upper (pot.trans bd)
    rw [p]; omega
  · exact root_bound _ _
  · dsimp [lo]
    have h : (2:ℤ)^(q-1)+(2:ℤ)^m ≤ weight q (root m e) := by exact_mod_cast hrootlo
    have hd : delta q≤(2:ℤ)^m := by exact_mod_cast hdelta
    linarith
  · dsimp [hi]
    have h : (weight q (root m e):ℤ)+(2:ℤ)^m ≤ (2:ℤ)^q := by exact_mod_cast hroothi
    have hd : delta q≤(2:ℤ)^m := by exact_mod_cast hdelta
    linarith
  · simp [potential_root he,u,S,flow]

end RU8
