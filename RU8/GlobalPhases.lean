module

public import RU8.RootBounds

@[expose] public section
namespace RU8

/-- All states in a controlled approximate phase, not a single path: once both
weight envelopes and the potential recurrence are numerically certified, every
adaptive prefix can be joined to a winning strategy at the first phase boundary. -/
theorem approximate_prefix {m e z R q : ℕ} (hR : 1≤R) (hz : 1≤z) (hq : R≤q)
    (lo hi u : ℕ → ℤ)
    (henv : ∀ r, R≤r → r<q →
      2*lo r+2*(r^e:ℕ) ≤ lo (r+1) ∧
      hi (r+1)+2*(r^e:ℕ) ≤ 2*hi r ∧
      ((z:ℤ)+1)*u (r+1)+2*(z:ℤ)*(z^e:ℕ) ≤ 2*(z:ℤ)*u r)
    (tail : ∀ s : State m, budgetBound e s →
      lo R≤weight R s → (weight R s:ℤ)≤hi R → (potential z s:ℤ)≤u R →
      ∃ tr : Tree m 2 R, Wins tr s)
    (s : State m) (hs : budgetBound e s)
    (hl : lo q≤weight q s) (hh : (weight q s:ℤ)≤hi q) (hu : (potential z s:ℤ)≤u q) :
    ∃ tr : Tree m 2 q, Wins tr s := by
  induction q generalizing s with
  | zero => omega
  | succ r ih =>
    by_cases heq : r+1 = R
    · subst R
      exact tail s hs hl hh hu
    have hr : R≤r := by omega
    obtain ⟨le',hi',uu⟩ := henv r hr (by omega)
    obtain ⟨Q,hQ⟩ := approximate_phase_step (r:=r) s hs (by omega) hz
    have branch (b : Bool) : ∃ tr : Tree m 2 r, Wins tr (step s Q b) := by
      obtain ⟨hb,w1,w2,pu⟩ := hQ b
      have pu' := (mul_le_mul_of_nonneg_left hu (by positivity : 0≤(z:ℤ)+1))
      have pp : (potential z (step s Q b):ℤ) ≤ u r := by
        have hpp : 2*(z:ℤ)*(potential z (step s Q b):ℤ) ≤ 2*(z:ℤ)*u r := by linarith
        exact le_of_mul_le_mul_left hpp (by exact_mod_cast (show 0<2*z by omega))
      exact ih hr (fun i a b => henv i a (by omega)) (step s Q b) hb (by omega) (by omega) pp
    obtain ⟨ty,hy⟩ := branch true
    obtain ⟨tn,hn⟩ := branch false
    exact ⟨.ask Q ty tn,hy,hn⟩

/-- Iterate the exact two-interval splits down to the finishing threshold. The
volume half-capacity invariant is proved here; the potential profile is numerical
and must still be constructed from m,e before obtaining an all-e global theorem. -/
theorem exact_prefix {m e z R q : ℕ} (hR : 1≤R) (hz : 1≤z) (hq : R≤q)
    (u : ℕ → ℤ)
    (henv : ∀ r, R≤r → r<q →
      128*(((e+1)*(r+1)^e:ℕ):ℤ)*u (r+1)≤(2^(r+1):ℕ) ∧
      128*((e+1)*(r+1)^e)≤2^(r+1) ∧
      ((z:ℤ)+1)*u (r+1)+2*(z:ℤ)*(z^e:ℕ) ≤ 2*(z:ℤ)*u r)
    (tail : ∀ s : State m, budgetBound e s →
      2^R ≤ 2*weight R s → weight R s ≤ 2^R → (potential z s:ℤ)≤u R →
      ∃ tr : Tree m 2 R, Wins tr s)
    (s : State m) (hs : budgetBound e s)
    (hl : 2^q≤2*weight q s) (hh : weight q s≤2^q) (hu : (potential z s:ℤ)≤u q) :
    ∃ tr : Tree m 2 q, Wins tr s := by
  induction q generalizing s with
  | zero => omega
  | succ r ih =>
    by_cases heq : r+1 = R
    · subst R
      exact tail s hs hl hh hu
    have hr : R≤r := by omega
    obtain ⟨sp,cap,uu⟩ := henv r hr (by omega)
    have ha := (activeCount_le_potential (s:=s) hz).trans hu
    have hsp := (mul_le_mul_of_nonneg_left ha (by positivity :
      0≤128*(((e+1)*(r+1)^e:ℕ):ℤ))).trans sp
    obtain ⟨Q,hy,hn,hQ⟩ := exact_phase_step s hs hz hl hsp cap
    obtain ⟨hhy,hhn,hly,hln⟩ := exact_capacity_positive (by omega : 1≤r) hl hh
    have branch (b : Bool) : ∃ tr : Tree m 2 r, Wins tr (step s Q b) := by
      obtain ⟨hb,pu⟩ := hQ b
      have pu' := (mul_le_mul_of_nonneg_left hu (by positivity : 0≤(z:ℤ)+1))
      have pp : (potential z (step s Q b):ℤ) ≤ u r := by
        have hpp : 2*(z:ℤ)*(potential z (step s Q b):ℤ) ≤ 2*(z:ℤ)*u r := by linarith
        exact le_of_mul_le_mul_left hpp (by exact_mod_cast (show 0<2*z by omega))
      apply ih hr (fun i a b => henv i a (by omega)) (step s Q b) hb _ _ pp
      · cases b with
        | false => simpa [hn] using hln
        | true => simpa [hy] using hly
      · cases b with
        | false => simpa [hn] using hhn
        | true => simpa [hy] using hhy
    obtain ⟨ty,hTy⟩ := branch true
    obtain ⟨tn,hTn⟩ := branch false
    exact ⟨.ask Q ty tn,hTy,hTn⟩


/-- Switching the potential scale at the phase boundary strictly retains its
dependence on the initial scale. This is stronger than simple monotonicity. -/
theorem rescale_upot {a b : ℕ} (h : a≤b) (j : Option ℕ) :
    b*upot a j ≤ a*upot b j := by
  cases j with
  | none => simp [upot]
  | some j =>
    cases j with
    | zero => simp [upot]
    | succ k =>
      simp only [upot,pow_succ]
      calc
        b*(a^k*a) = (a*b)*a^k := by ring
        _ ≤ (a*b)*b^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)
        _ = a*(b^k*b) := by ring

theorem rescale_potential {m a b : ℕ} (h : a≤b) (s : State m) :
    b*potential a s ≤ a*potential b s := by
  unfold potential
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _=>rescale_upot h (s x))

theorem potential_root {m e z : ℕ} (he : 0<e) :
    potential z (root m e) = 2^m*z^e := by
  cases e with
  | zero => omega
  | succ e => simp [potential,root,upot]

/-- At the final boundary a numerical cap on the potential controls the number
of exceptional candidates and therefore the total remaining positive budget. -/
theorem finish_of_potential_bound {m e R t z : ℕ} (H : ℤ)
    (hz : 1≤z) (ht : t<R) (hmass : (e:ℤ)*H≤(t:ℕ))
    (hnum : ∀ k : ℕ, R-t<k→k≤R→128*(((e+1)*k^e:ℕ):ℤ)*H≤(2^k:ℕ) ∧
      128*((e+1)*k^e)≤2^k) (s : State m) (hs : budgetBound e s)
    (hl : 2^R≤2*weight R s) (hh : weight R s≤2^R) (hu : (potential z s:ℤ)≤H) :
    ∃ tr : Tree m 2 R, Wins tr s := by
  have ha := (activeCount_le_potential (s:=s) hz).trans hu
  have mass := (budgetMass_le s hs).trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans hmass)
  exact finish_sparse s H hs ha mass ht hl hh hnum

end RU8
