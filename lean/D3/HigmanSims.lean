import D3.Basic
import D3.Spectral
import D3.HSData

/-! # The Higman-Sims graph needs at least 135 deletions -/

namespace D3

open Finset

theorem pop_eq (n x : ℕ) : pop n x = ∑ i ∈ range n, if x.testBit i then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- The Higman-Sims graph. -/
def HS : SimpleGraph (Fin 100) where
  Adj i j := adjH i j = true
  symm := ⟨fun i j h => by rw [adjH_symm j j.2 i i.2]; exact h⟩
  loopless := ⟨fun i h => by rw [adjH_irrefl i i.2] at h; exact absurd h (by simp)⟩

instance : DecidableRel HS.Adj := fun i j => inferInstanceAs (Decidable (adjH i j = true))

theorem HS_common (a b : Fin 100) :
    ∑ v, (if HS.Adj a v ∧ HS.Adj b v then 1 else 0) = if a = b then 22 else if HS.Adj a b then 0 else 6 := by
  have h := adjH_common a a.2 b b.2
  rw [pop_eq, ← Fin.sum_univ_eq_sum_range
    (fun i => if ((rows.getD a 0) &&& (rows.getD b 0)).testBit i then 1 else 0) 100] at h
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (h.trans ?_)
  · refine if_congr ?_ rfl rfl
    rw [Nat.testBit_land, Bool.and_eq_true]
    exact Iff.rfl
  · exact if_congr Fin.ext_iff.symm rfl (if_congr Iff.rfl rfl rfl)

theorem HS_no_triangle (a b c : Fin 100) (hab : HS.Adj a b) (hac : HS.Adj a c) : ¬ HS.Adj b c := by
  intro hbc
  have h := HS_common a b
  rw [ite_eq_right hab.ne, ite_eq_left hab] at h
  have := (Finset.sum_eq_zero_iff.1 h) c (mem_univ c)
  rw [ite_eq_left ⟨hac, hbc⟩] at this
  exact one_ne_zero this

theorem HS_cliqueFree : HS.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact HS_no_triangle a b c hab hac hbc

/-- The adjacency matrix with rational entries. -/
def AH (a b : Fin 100) : ℚ := if HS.Adj a b then 1 else 0

theorem AH_symm (a b : Fin 100) : AH a b = AH b a := if_congr (HS.adj_comm a b) rfl rfl

theorem AH_common (a b : Fin 100) :
    ∑ v, AH v a * AH v b = (if a = b then 16 else 0) - 6 * AH a b + 6 := by
  have h : ((∑ v, (if HS.Adj a v ∧ HS.Adj b v then 1 else 0) : ℕ) : ℚ)
      = ((if a = b then 22 else if HS.Adj a b then 0 else 6 : ℕ) : ℚ) := congrArg _ (HS_common a b)
  have e : ∀ v, AH v a * AH v b = ((if HS.Adj a v ∧ HS.Adj b v then 1 else 0 : ℕ) : ℚ) := by
    intro v
    rw [AH_symm v a, AH_symm v b]
    unfold AH
    by_cases h1 : HS.Adj a v <;> by_cases h2 : HS.Adj b v <;> simp [h1, h2]
  simp only [e]
  rw [← Nat.cast_sum, h]
  unfold AH
  by_cases hab : a = b
  · subst hab; simp; norm_num
  · by_cases h1 : HS.Adj a b <;> simp [hab, h1]

theorem AH_srg : IsSRG AH where
  card := by simp
  symm := AH_symm
  zero_one a b := by unfold AH; split_ifs <;> simp
  diag a := by simp [AH]
  degree a := by
    have h := AH_common a a
    have e : ∀ v, AH v a * AH v a = AH v a := fun v => by unfold AH; split_ifs <;> simp
    simp only [e] at h
    rw [h]; simp [AH]; norm_num
  common := AH_common

theorem HS_lower (c : Fin 100 → Fin 3) : 2 * 135 ≤ mono2 HS c := by
  have key : ((mono2 HS c : ℕ) : ℚ)
      = ∑ i : Fin 3, ∑ v, (if c v = i then 1 else 0) * ∑ a, AH v a * (if c a = i then 1 else 0) := by
    rw [mono2_def]
    push_cast
    rw [Finset.sum_comm (s := (univ : Finset (Fin 3)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold AH
    by_cases h1 : HS.Adj u v
    · by_cases h2 : c u = c v
      · simp [h1, h2]
      · have : ∀ i : Fin 3, ¬ (c u = i ∧ c v = i) := fun i h => h2 (h.1.trans h.2.symm)
        rw [ite_eq_right (by simp [h2])]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        by_cases h3 : c u = i
        · have h4 : c v ≠ i := fun h => this i ⟨h3, h⟩
          simp [h4]
        · simp [h3]
    · simp [h1]
  have low := Finset.sum_le_sum fun (i : Fin 3) (_ : i ∈ univ) =>
    internal AH_srg (fun v => if c v = i then 1 else 0) (fun v => by split_ifs <;> simp)
  rw [← key] at low
  have size : ∑ i : Fin 3, ∑ v, (if c v = i then (1 : ℚ) else 0) = 100 := by
    rw [Finset.sum_comm]; simp
  simp only [Fin.sum_univ_three] at low size
  have h : (269 : ℚ) < (mono2 HS c : ℕ) := by linarith
  exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h : 269 < mono2 HS c)

theorem D_HS : 135 ≤ D 3 HS := le_D (by norm_num) _ HS_lower

theorem D_blowup_HS (m : ℕ) : 135 * m ^ 2 ≤ D 3 (blowup HS m) := by
  rw [D_blowup (by norm_num), mul_comm]
  exact Nat.mul_le_mul_left _ D_HS

end D3
