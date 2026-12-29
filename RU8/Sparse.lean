module

public import RU8.Correction

@[expose] public section

namespace RU8.FiniteSplit

lemma mass_le_of_pointwise {f g : ℕ → ℤ} {l u : ℕ}
    (hlu : l≤u) (h : ∀ i, l≤i → i<u → f i≤g i) : mass f l u≤mass g l u := by
  induction u generalizing l with
  | zero =>
    have : l=0 := by omega
    rw [this,mass_same,mass_same]
  | succ u ih =>
    by_cases hz : l=u+1
    · rw [hz,mass_same,mass_same]
    · rw [mass_right,mass_right]
      have hprev := ih (l := l) (by omega) (fun i hi hj => h i hi (by omega))
      have hnow := h u (by omega) (by omega)
      omega

lemma mass_affine (o a : ℕ → ℤ) (L : ℤ) (l u : ℕ) :
    mass (fun i => o i+L*a i) l u = mass o l u + L*mass a l u := by
  simp only [mass,pref,Finset.sum_add_distrib,← Finset.mul_sum,mul_sub]
  omega

lemma mass_le_ordinary_plus_active {v o a : ℕ → ℤ} {n l u : ℕ} {L : ℤ}
    (hlu : l≤u) (hun : u≤n) (h : ∀ i<n, v i≤o i+L*a i) :
    mass v l u≤mass o l u+L*mass a l u := by
  have hh := mass_le_of_pointwise (f := v) (g := fun i=>o i+L*a i) hlu
    (fun i _ hi => h i (hi.trans_le hun))
  rwa [mass_affine] at hh

lemma mass_partition (v : ℕ → ℤ) (l u n : ℕ) :
    pref v n = mass v 0 l + mass v l u + mass v u n := by
  unfold mass
  rw [pref_zero]
  omega

/-- Sufficient density estimates for both the inside and the outside of an approximately
balanced interval. Q is the power-of-two capacity, W the volume, and H the total
number of active marks. The two constants 128 are exactly the regime used in CP02. -/
theorem enough_ordinary {score w o a : ℕ → ℤ} {n l u : ℕ} {L Q : ℤ}
    (hL : 1≤L)
    (h : ∀ i<n, 0≤o i ∧ 0≤a i ∧ o i+a i≤1)
    (hscoreLo : ∀ i<n, o i≤score i)
    (hscoreHi : ∀ i<n, score i≤o i+L*a i)
    (hweightHi : ∀ i<n, w i≤o i+L*a i)
    (hvol : Q≤2*pref w n)
    (hsparse : 128*(L*pref a n)≤Q)
    (hcap : 128*L≤Q)
    (hlu : l≤u) (hun : u≤n) (hg : good score n L l u) :
    (L+1)*(mass a l u+1) ≤ mass o l u ∧
      (L+1)*(mass a 0 l+mass a u n+2) ≤ mass o 0 l+mass o u n := by
  let H := pref a n
  let P := pref o n
  let A := pref score n
  let W := pref w n
  have hA : P≤A := by
    have hh := mass_le_of_pointwise (f:=o) (g:=score) (l:=0) (u:=n) (Nat.zero_le n)
      (fun i _ hi=>hscoreLo i hi)
    simpa [mass,pref_zero,P,A] using hh
  have hW : W≤P+L*H := by
    have hh := mass_le_ordinary_plus_active (v:=w) (o:=o) (a:=a) (l:=0) (u:=n)
      (L:=L) (Nat.zero_le n) le_rfl hweightHi
    simpa [mass,pref_zero,W,P,H] using hh
  have hnLeft := mass_nonneg (v:=a) (n:=n) (fun i hi=>(h i hi).2.1)
    (Nat.zero_le l) (hlu.trans hun)
  have hnInside := mass_nonneg (v:=a) (n:=n) (fun i hi=>(h i hi).2.1) hlu hun
  have hnRight := mass_nonneg (v:=a) (n:=n) (fun i hi=>(h i hi).2.1) hun le_rfl
  have haPartition := mass_partition a l u n
  have hsPartition := mass_partition score l u n
  have hHinside : mass a l u≤H := by unfold H; omega
  have hHout : mass a 0 l+mass a u n≤H := by unfold H; omega
  have hLinside := mul_le_mul_of_nonneg_left hHinside (show 0≤L by omega)
  have hLout := mul_le_mul_of_nonneg_left hHout (show 0≤L by omega)
  have hSin := mass_le_ordinary_plus_active (v:=score) (o:=o) (a:=a) (L:=L)
    hlu hun hscoreHi
  have hSleft := mass_le_ordinary_plus_active (v:=score) (o:=o) (a:=a) (L:=L)
    (Nat.zero_le l) (hlu.trans hun) hscoreHi
  have hSright := mass_le_ordinary_plus_active (v:=score) (o:=o) (a:=a) (L:=L)
    hun le_rfl hscoreHi
  have hSout : mass score 0 l+mass score u n ≤
      mass o 0 l+mass o u n+L*(mass a 0 l+mass a u n) := by
    rw [mul_add]
    omega
  have hGapIn : W-3*(L*H)-2*L≤2*mass o l u := by
    unfold good at hg
    unfold A W H P at *
    omega
  have hGapOut : W-3*(L*H)-2*L≤2*(mass o 0 l+mass o u n) := by
    unfold good at hg
    unfold A W H P at *
    omega
  have hlarge : 7*(L*H)+10*L ≤ W := by
    unfold H W
    omega
  have hExpand : 2*L*(H+2)=2*(L*H)+4*L := by
    rw [mul_add, mul_assoc]
    rw [show 2*L*2=4*L by omega]
  have hUpper : 2*(2*L*(H+2)) ≤ W-3*(L*H)-2*L := by rw [hExpand]; omega
  constructor
  · have hsmall : (L+1)*(mass a l u+1) ≤ 2*L*(H+2) := by
      calc
        _ ≤ (2*L)*(mass a l u+1) := mul_le_mul_of_nonneg_right (by omega) (by omega)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · have hsmall : (L+1)*(mass a 0 l+mass a u n+2) ≤ 2*L*(H+2) := by
      calc
        _ ≤ (2*L)*(mass a 0 l+mass a u n+2) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- The sparse-state geometric result: an exact score half using two ordinary intervals
and the approximate secondary measure on the actual original order. -/
theorem sparse_split {score b w o a : ℕ → ℤ} {n : ℕ} {L M Q : ℤ}
    (hL : 1≤L) (hM : 0<M)
    (ha : ∀ i<n, 0≤score i ∧ score i≤L)
    (hb : ∀ i<n, 0≤b i ∧ b i≤M)
    (h : ∀ i<n, 0≤o i ∧ 0≤a i ∧ o i+a i≤1)
    (hzero : ∀ i<n, a i=0 → score i=o i ∧ b i=0)
    (hscoreLo : ∀ i<n, o i≤score i)
    (hscoreHi : ∀ i<n, score i≤o i+L*a i)
    (hweightHi : ∀ i<n, w i≤o i+L*a i)
    (hvol : Q≤2*pref w n)
    (hsparse : 128*(L*pref a n)≤Q)
    (hcap : 128*L≤Q) :
    ∃ l₁ u₁ l₂ u₂ : ℕ, l₁≤u₁ ∧ u₁≤l₂ ∧ l₂≤u₂ ∧ u₂≤n ∧
      twoMass score l₁ u₁ l₂ u₂ = pref score n / 2 ∧
      pref b n / 2 - M < twoMass b l₁ u₁ l₂ u₂ ∧
      twoMass b l₁ u₁ l₂ u₂ ≤ pref b n / 2 := by
  apply split_correct (by omega : 0≤L) hM ha hb h hzero
  · intro l u hlu hun hg
    exact (enough_ordinary hL h hscoreLo hscoreHi hweightHi hvol hsparse hcap hlu hun hg).1
  · intro l u hlu hun hg
    exact (enough_ordinary hL h hscoreLo hscoreHi hweightHi hvol hsparse hcap hlu hun hg).2

end RU8.FiniteSplit
