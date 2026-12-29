module

public import RU8.StateSplit

@[expose] public section

namespace RU8
open FiniteSplit

/-- Replacing an empty approximate question by the whole line reverses its
discrepancies. The absolute bounds are preserved. -/
theorem approximate_query {m : ℕ} (a b : Universe m→ℤ) {L M : ℤ}
    (hL : 0≤L) (hM : 0<M)
    (ha : ∀ x, 0≤a x ∧ a x≤L) (hb : ∀ x, 0≤b x ∧ b x≤M) :
    ∃ q : Question m 2,
      -2*L≤2*selectedInt a q-(∑ x : Universe m,a x) ∧
      2*selectedInt a q-(∑ x : Universe m,a x)≤2*L ∧
      -2*M≤2*selectedInt b q-(∑ x : Universe m,b x) ∧
      2*selectedInt b q-(∑ x : Universe m,b x)≤2*M := by
  have ha' : ∀ i<2^m, 0≤extend a i ∧ extend a i≤L := by
    intro i hi
    simpa only [extend_at _ hi] using ha ⟨i,hi⟩
  have hb' : ∀ i<2^m, 0≤extend b i ∧ extend b i≤M := by
    intro i hi
    simpa only [extend_at _ hi] using hb ⟨i,hi⟩
  obtain ⟨l,u,hlu,hun,hg,hlo,hhi⟩ := finite_two_measure_split hL hM ha' hb'
  unfold good at hg
  have hg' : -2*L≤2*mass (extend a) l u-(∑ x : Universe m,a x) ∧
      2*mass (extend a) l u-(∑ x : Universe m,a x)≤2*L := by
    simpa only [pref_extend] using hg
  have hlo' : (∑ x : Universe m,b x)/2-M<mass (extend b) l u := by
    simpa only [pref_extend] using hlo
  have hhi' : mass (extend b) l u≤(∑ x : Universe m,b x)/2 := by
    simpa only [pref_extend] using hhi
  clear hg hlo hhi
  by_cases h : l<u
  · let q := questionOne m 2 l u h hun (by omega)
    have hsa : selectedInt a q=mass (extend a) l u := sum_halfPoints a hlu hun
    have hsb : selectedInt b q=mass (extend b) l u := sum_halfPoints b hlu hun
    exact ⟨q,by rw [hsa]; omega,by rw [hsa]; omega,by rw [hsb]; omega,by rw [hsb]; omega⟩
  · have h' : l=u := by omega
    rw [h',mass_same] at hg' hlo' hhi'
    refine ⟨fullQuestion m,?_,?_,?_,?_⟩ <;> simp only [selectedInt,fullQuestion_points] <;> omega

/-- Integer signed child discrepancies; both are controlled, irrespective of parity. -/
lemma approximate_weight {m k r : ℕ} (s : State m) (q : Question m k) (L : ℤ)
    (hlo : -2*L ≤ 2*(selectedScore r s q:ℤ)-(totalScore r s:ℤ))
    (hhi : 2*(selectedScore r s q:ℤ)-(totalScore r s:ℤ)≤2*L) :
    ∀ ans : Bool,
      -2*L≤2*(weight r (step s q ans):ℤ)-(weight (r+1) s:ℤ) ∧
      2*(weight r (step s q ans):ℤ)-(weight (r+1) s:ℤ)≤2*L := by
  have hp := weight_yes_base r s q
  have hc := weight_one_step_base r s
  have he := weight_step_exact r s q
  zify at hp hc he
  intro ans
  cases ans <;> omega

/-- Actual potential on states. -/
def potential {m : ℕ} (z : ℕ) (s : State m) : ℕ :=
  ∑ x : Universe m, upot z (s x)

def potentialBase {m : ℕ} (z : ℕ) (s : State m) : ℕ :=
  ∑ x : Universe m, upot z (decBudget (s x))

def potentialScore (z : ℕ) (b : Option ℕ) : ℤ :=
  (upot z b : ℤ) - (upot z (decBudget b):ℤ)

lemma upot_decay_le {z : ℕ} (hz : 1≤z) (b : Option ℕ) :
    upot z (decBudget b)≤upot z b := by
  have h := upot_decay_scaled z b
  have hh : upot z (decBudget b)≤z*upot z (decBudget b) := by
    simpa using Nat.mul_le_mul_right (upot z (decBudget b)) hz
  exact hh.trans h

lemma potential_score_nonneg {z : ℕ} (hz : 1≤z) (b : Option ℕ) :
    0≤potentialScore z b := by
  unfold potentialScore
  exact sub_nonneg.mpr (by exact_mod_cast upot_decay_le hz b)

lemma potential_score_le (z : ℕ) (b : Option ℕ) :
    potentialScore z b≤(upot z b : ℤ) := by unfold potentialScore; omega

lemma potential_score_zero (z : ℕ) (b : Option ℕ) (h : activeInd b=0) :
    potentialScore z b=0 := by
  cases b with
  | none => rfl
  | some j => cases j <;> simp [activeInd,potentialScore,upot,decBudget] at *

lemma potential_base_scaled {m : ℕ} (z : ℕ) (s : State m) :
    z * potentialBase z s≤potential z s := by
  unfold potentialBase potential
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _=>upot_decay_scaled z (s x))

lemma potential_score_total {m : ℕ} (z : ℕ) (s : State m) :
    ∑ x : Universe m,potentialScore z (s x) =
      (potential z s:ℤ)-(potentialBase z s:ℤ) := by
  simp [potentialScore,potential,potentialBase,Finset.sum_sub_distrib]

lemma potential_yes {m k : ℕ} (z : ℕ) (s : State m) (q : Question m k) :
    (potential z (step s q true):ℤ) =
    (potentialBase z s:ℤ)+selectedInt (fun x=>potentialScore z (s x)) q := by
  unfold potential potentialBase selectedInt
  have hf : (Finset.univ.filter (fun x : Universe m=>x∈q.points))=q.points := by ext x; simp
  rw [←hf,Finset.sum_filter]
  push_cast
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : x∈q.points
  · simp [step,h,potentialScore]
  · simp [step,h]

lemma potential_children {m k : ℕ} (z : ℕ) (s : State m) (q : Question m k) :
    potential z (step s q true)+potential z (step s q false)=
    potential z s+potentialBase z s := by
  unfold potential potentialBase
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : x∈q.points <;> simp [step,h,Nat.add_comm]

/-- Scaled potential recurrence avoids fractional quantities:
  U' ≤ (1+1/z)U/2 + M. -/
theorem potential_recurrence {m k : ℕ} {z : ℕ} (s : State m) (q : Question m k) {M : ℤ}
    (hlo : -2*M ≤ 2*selectedInt (fun x=>potentialScore z (s x)) q -
      ∑ x : Universe m,potentialScore z (s x))
    (hhi : 2*selectedInt (fun x=>potentialScore z (s x)) q -
      ∑ x : Universe m,potentialScore z (s x)≤2*M) :
    ∀ ans : Bool,
      2*(z:ℤ)*(potential z (step s q ans):ℤ) ≤
      ((z:ℤ)+1)*(potential z s:ℤ)+2*(z:ℤ)*M := by
  rw [potential_score_total] at hlo hhi
  have hy := potential_yes z s q
  have hc := potential_children z s q
  have hb := potential_base_scaled z s
  have hc' : (potential z (step s q true):ℤ)+(potential z (step s q false):ℤ)=
      (potential z s:ℤ)+(potentialBase z s:ℤ) := by exact_mod_cast hc
  have hb' : (z:ℤ)*(potentialBase z s:ℤ)≤(potential z s:ℤ) := by exact_mod_cast hb
  intro ans
  have hhalf : 2*(potential z (step s q ans):ℤ)≤
      (potential z s:ℤ)+(potentialBase z s:ℤ)+2*M := by cases ans <;> omega
  have hm := mul_le_mul_of_nonneg_left hhalf (show (0:ℤ)≤z by positivity)
  nlinarith only [hm,hb']

end RU8
