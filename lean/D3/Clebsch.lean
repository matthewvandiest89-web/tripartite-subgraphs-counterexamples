import D3.Basic
import D3.Search

/-! # The Clebsch graph needs three deletions -/

namespace D3

open Finset

theorem adjN_comm (i j : ℕ) : adjN i j = adjN j i := by
  unfold adjN; rw [Nat.xor_comm]

/-- The Clebsch graph. -/
def clebsch : SimpleGraph (Fin 16) where
  Adj i j := adjN i j = true
  symm := ⟨fun i j h => by rw [adjN_comm]; exact h⟩
  loopless := ⟨fun i h => by simp [adjN] at h⟩

instance : DecidableRel clebsch.Adj := fun i j => inferInstanceAs (Decidable (adjN i j = true))

theorem clebsch_degree (i : Fin 16) : clebsch.degree i = 5 := by
  revert i; decide +kernel

theorem clebsch_card_edges : clebsch.edgeFinset.card = 40 := by decide +kernel

theorem clebsch_no_triangle : ∀ a b c : Fin 16, clebsch.Adj a b → clebsch.Adj a c → ¬ clebsch.Adj b c := by
  decide +kernel

theorem clebsch_cliqueFree : clebsch.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact clebsch_no_triangle a b c hab hac hbc

/-- The list of the colours of `n-1, …, 0`. -/
def lst (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => f n :: lst f n

theorem length_lst (f : ℕ → ℕ) (n : ℕ) : (lst f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lst, ih]

theorem eC_mono (f : ℕ → ℕ) (n m : ℕ) : eC (lst f n) ≤ eC (lst f (n + m)) := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih.trans (Nat.le_add_left _ _)

theorem go_sound (f : ℕ → ℕ) (hf : ∀ i, f i < 3) (n : ℕ) :
    ∀ m, go n (lst f m) (eC (lst f m)) = true → 3 ≤ eC (lst f (m + n)) := by
  induction n with
  | zero => intro m h; simpa [go] using h
  | succ n ih =>
    intro m h
    simp only [go, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨h0, h1⟩, h2⟩
    · exact h.trans (eC_mono f m (n + 1))
    · have := ih (m + 1)
      rw [show m + (n + 1) = m + 1 + n by omega]
      apply this
      have h3 := hf m
      simp only [lst, eC]
      interval_cases f m <;> assumption

theorem cnt_lst (f : ℕ → ℕ) (v x n : ℕ) :
    cnt v x (lst f n) = ∑ j ∈ range n, if adjN v j = true ∧ x = f j then 1 else 0 := by
  induction n with
  | zero => simp [lst, cnt]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.add_comm (cnt v x (lst f n))]
    change (if adjN v (lst f n).length && f n == x then 1 else 0) + cnt v x (lst f n) = _
    rw [length_lst]
    congr 1
    by_cases h1 : adjN v n = true <;> by_cases h2 : x = f n
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1]
    · simp [h1]

theorem two_eC (f : ℕ → ℕ) (n : ℕ) :
    2 * eC (lst f n) = ∑ i ∈ range n, ∑ j ∈ range n, if adjN i j = true ∧ f i = f j then 1 else 0 := by
  induction n with
  | zero => simp [lst, eC]
  | succ n ih =>
    have e1 : ∑ i ∈ range n, (if adjN i n = true ∧ f i = f n then 1 else 0) = cnt n (f n) (lst f n) := by
      rw [cnt_lst]
      exact Finset.sum_congr rfl fun i _ => by simp only [adjN_comm i n, eq_comm (a := f i)]
    have e2 : adjN n n = false := by simp [adjN]
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [← ih, e1, ← cnt_lst]
    simp only [lst, eC, length_lst, e2, Bool.false_eq_true, false_and, ite_false]
    ring

/-- Every 3-colouring of the Clebsch graph has at least three monochromatic edges. -/
theorem clebsch_lower (c : Fin 16 → Fin 3) : 2 * 3 ≤ mono2 clebsch c := by
  set f : ℕ → ℕ := fun n => if h : n < 16 then c ⟨n, h⟩ else 0 with hf
  have hf3 : ∀ i, f i < 3 := fun i => by
    simp only [hf]; split_ifs
    · exact (c _).2
    · norm_num
  have h1 : 3 ≤ eC (lst f 16) := go_sound f hf3 16 0 go_true
  have h2 := two_eC f 16
  have h3 : mono2 clebsch c = ∑ i ∈ range 16, ∑ j ∈ range 16, if adjN i j = true ∧ f i = f j then 1 else 0 := by
    rw [mono2_def, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range 16, if adjN i j = true ∧ f i = f j then 1 else 0) 16]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => if adjN i j = true ∧ f i = f j then 1 else 0) 16]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (f i = f j) ↔ c i = c j := by simp [hf, Fin.ext_iff]
    exact if_congr (and_congr Iff.rfl this.symm) rfl rfl
  rw [h3, ← h2]
  exact Nat.mul_le_mul_left 2 h1

/-- An optimal colouring: the neighbourhoods of the adjacent vertices `0` and `1`, and the rest. -/
def optimal (i : Fin 16) : Fin 3 := if clebsch.Adj 0 i then 0 else if clebsch.Adj 1 i then 1 else 2

theorem D_clebsch : D 3 clebsch = 3 := by
  apply le_antisymm
  · have h := D_le clebsch optimal
    have : mono2 clebsch optimal = 6 := by
      rw [mono2_def]; decide +kernel
    omega
  · exact le_D (by norm_num) _ clebsch_lower

end D3
