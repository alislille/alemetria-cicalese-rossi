module

public import RU8.Sparse
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace RU8

open FiniteSplit

/-- Extend values defined on Fin N by zero beyond its right endpoint. No point of the
original universe is moved or removed. -/
def extend {N : ℕ} (v : Fin N → ℤ) (i : ℕ) : ℤ :=
  if h : i<N then v ⟨i,h⟩ else 0

@[simp] lemma extend_fin {N : ℕ} (v : Fin N → ℤ) (x : Fin N) :
    extend v x.val = v x := by simp [extend,x.isLt]

lemma pref_extend {N : ℕ} (v : Fin N → ℤ) :
    pref (extend v) N = ∑ x : Fin N, v x := by
  unfold pref
  rw [← Fin.sum_univ_eq_sum_range]
  simp

lemma mask_mass (v : ℕ→ℤ) {N l u : ℕ} (hlu : l≤u) (hun : u≤N) :
    (∑ i ∈ Finset.range N, if l≤i ∧ i<u then v i else 0) = mass v l u := by
  classical
  rw [← Finset.sum_filter]
  have hset : (Finset.range N).filter (fun i => l≤i ∧ i<u) =
      Finset.range u \ Finset.range l := by
    ext i
    simp [Finset.mem_range]
    omega
  rw [hset]
  have hsum : (∑ i ∈ Finset.range u \ Finset.range l, v i) +
      (∑ i ∈ Finset.range l, v i) = ∑ i ∈ Finset.range u, v i :=
    Finset.sum_sdiff (Finset.range_mono (by omega))
  unfold mass pref
  omega

def halfPoints (N l u : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun x => l≤x.val ∧ x.val<u)

def twoPoints (N l₁ u₁ l₂ u₂ : ℕ) : Finset (Fin N) :=
  halfPoints N l₁ u₁ ∪ halfPoints N l₂ u₂

@[simp] lemma mem_halfPoints {N l u : ℕ} {x : Fin N} :
    x ∈ halfPoints N l u ↔ l≤x.val ∧ x.val<u := by simp [halfPoints]

lemma halfPoints_empty {N l u : ℕ} (h : u≤l) : halfPoints N l u = ∅ := by
  ext x
  simp
  omega

lemma sum_halfPoints {N l u : ℕ} (v : Fin N → ℤ) (hlu : l≤u) (hun : u≤N) :
    ∑ x ∈ halfPoints N l u, v x = mass (extend v) l u := by
  unfold halfPoints
  rw [Finset.sum_filter]
  calc
    _ = ∑ x : Fin N, if l≤x.val ∧ x.val<u then extend v x.val else 0 := by simp
    _ = ∑ i ∈ Finset.range N, if l≤i ∧ i<u then extend v i else 0 :=
      Fin.sum_univ_eq_sum_range (fun i => if l≤i ∧ i<u then extend v i else 0) N
    _ = _ := mask_mass _ hlu hun

lemma halfPoints_disjoint {N l₁ u₁ l₂ u₂ : ℕ} (h : u₁≤l₂) :
    Disjoint (halfPoints N l₁ u₁) (halfPoints N l₂ u₂) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_halfPoints] at hx hy
  omega

lemma sum_twoPoints {N l₁ u₁ l₂ u₂ : ℕ} (v : Fin N→ℤ)
    (h₁ : l₁≤u₁) (h₂ : u₁≤l₂) (h₃ : l₂≤u₂) (h₄ : u₂≤N) :
    ∑ x ∈ twoPoints N l₁ u₁ l₂ u₂, v x = twoMass (extend v) l₁ u₁ l₂ u₂ := by
  unfold twoPoints twoMass
  rw [Finset.sum_union (halfPoints_disjoint h₂),sum_halfPoints v h₁ (by omega),
    sum_halfPoints v h₃ h₄]

/-- One nonempty half-open interval becomes one ordinary closed interval. -/
def questionOne (m k l u : ℕ) (hlu : l<u) (hun : u≤2^m) (hk : 1≤k) :
    Question m k where
  points := halfPoints (2^m) l u
  nonempty := ⟨⟨l,by omega⟩, by simp [hlu]⟩
  intervals := [(⟨l,by omega⟩,⟨u-1,by omega⟩)]
  length_le := by simpa using hk
  proper := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    change l≤u-1
    omega
  ordered := by simp
  covers := by
    intro x
    simp
    change (l≤x.val ∧ x.val<u) ↔ (l≤x.val ∧ x.val≤u-1)
    omega

/-- Two ordered nonempty components become two ordinary closed intervals. -/
def questionTwo (m k l₁ u₁ l₂ u₂ : ℕ) (h₁ : l₁<u₁) (h₂ : u₁≤l₂)
    (h₃ : l₂<u₂) (h₄ : u₂≤2^m) (hk : 2≤k) : Question m k where
  points := twoPoints (2^m) l₁ u₁ l₂ u₂
  nonempty := ⟨⟨l₁,by omega⟩, by simp [twoPoints,h₁]⟩
  intervals := [(⟨l₁,by omega⟩,⟨u₁-1,by omega⟩),(⟨l₂,by omega⟩,⟨u₂-1,by omega⟩)]
  length_le := by simpa using hk
  proper := by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl
    · change l₁≤u₁-1
      omega
    · change l₂≤u₂-1
      omega
  ordered := by
    simp
    omega
  covers := by
    intro x
    simp [twoPoints]
    change (l₁≤x.val ∧ x.val<u₁ ∨ l₂≤x.val ∧ x.val<u₂) ↔
      (l₁≤x.val ∧ x.val≤u₁-1 ∨ l₂≤x.val ∧ x.val≤u₂-1)
    omega

/-- Empty pieces are discarded, not turned into fictitious interval endpoints. -/
theorem question_of_twoPoints {m l₁ u₁ l₂ u₂ : ℕ}
    (h₁ : l₁≤u₁) (h₂ : u₁≤l₂) (h₃ : l₂≤u₂) (h₄ : u₂≤2^m)
    (hne : (twoPoints (2^m) l₁ u₁ l₂ u₂).Nonempty) :
    ∃ q : Question m 2, q.points=twoPoints (2^m) l₁ u₁ l₂ u₂ := by
  by_cases ha : l₁<u₁
  · by_cases hb : l₂<u₂
    · exact ⟨questionTwo m 2 l₁ u₁ l₂ u₂ ha h₂ hb h₄ (by omega),rfl⟩
    · refine ⟨questionOne m 2 l₁ u₁ ha (by omega) (by omega),?_⟩
      change halfPoints (2^m) l₁ u₁ = twoPoints (2^m) l₁ u₁ l₂ u₂
      unfold twoPoints
      rw [halfPoints_empty (N := 2^m) (l := l₂) (u := u₂) (by omega),Finset.union_empty]
  · by_cases hb : l₂<u₂
    · refine ⟨questionOne m 2 l₂ u₂ hb h₄ (by omega),?_⟩
      change halfPoints (2^m) l₂ u₂ = twoPoints (2^m) l₁ u₁ l₂ u₂
      unfold twoPoints
      rw [halfPoints_empty (N := 2^m) (l := l₁) (u := u₁) (by omega),Finset.empty_union]
    · unfold twoPoints at hne
      rw [halfPoints_empty (by omega : u₁≤l₁),halfPoints_empty (by omega : u₂≤l₂),
        Finset.union_empty] at hne
      simp at hne

def fullQuestion (m : ℕ) : Question m 2 := questionOne m 2 0 (2^m) (by positivity) le_rfl (by omega)

@[simp] lemma fullQuestion_points (m : ℕ) : (fullQuestion m).points = Finset.univ := by
  ext x
  change x ∈ halfPoints (2^m) 0 (2^m) ↔ _
  simp [x.isLt]

end RU8
