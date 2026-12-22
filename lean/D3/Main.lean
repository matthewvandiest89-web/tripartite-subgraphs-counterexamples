import D3.Clebsch
import D3.HigmanSims

/-! # The conjecture of Balogh, Clemen and Lidický on 3-partite subgraphs is false -/

namespace D3

/-- Conjecture 2.1 of Balogh, Clemen and Lidický: every triangle-free graph on `n` vertices can be made 3-partite by
deleting at most `n² / 121` edges. -/
def Conjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → 121 * D 3 G ≤ n ^ 2

/-- The most balanced blow-up of the Clebsch graph on exactly `n` vertices: vertex `i` lies in class `i mod 16`. -/
def G (n : ℕ) : SimpleGraph (Fin n) := clebsch.comap fun i => ⟨i % 16, Nat.mod_lt _ (by norm_num)⟩

theorem G_cliqueFree (n : ℕ) : (G n).CliqueFree 3 := cliqueFree_comap clebsch_cliqueFree _

/-- The balanced blow-up `F[m]` of the Clebsch graph needs exactly `3 m²` deletions. -/
theorem D_blowup_clebsch (m : ℕ) : D 3 (blowup clebsch m) = 3 * m ^ 2 := by
  rw [D_blowup (by norm_num), D_clebsch, mul_comm]

theorem D_G (n : ℕ) : 3 * (n / 16) ^ 2 ≤ D 3 (G n) := by
  let f : Fin 16 × Fin (n / 16) ↪ Fin n :=
    ⟨fun p => ⟨16 * p.2 + p.1, by have := p.1.2; have := p.2.2; omega⟩, fun p q h => by
      have h := Fin.ext_iff.1 h
      have := p.1.2; have := q.1.2
      simp only at h
      ext <;> omega⟩
  have e : (G n).comap f = blowup clebsch (n / 16) := by
    ext p q
    have h (p : Fin 16 × Fin (n / 16)) : (⟨(f p : ℕ) % 16, Nat.mod_lt _ (by norm_num)⟩ : Fin 16) = p.1 := by
      have := p.1.2
      ext
      change (16 * (p.2 : ℕ) + (p.1 : ℕ)) % 16 = p.1
      omega
    simp only [G, blowup, SimpleGraph.comap_adj]
    rw [h p, h q]
  rw [← D_blowup_clebsch, ← e]
  exact D_comap_le (by norm_num) _ _

/-- For every `n ≥ 80` there is a counterexample on exactly `n` vertices. -/
theorem counterexample (n : ℕ) (hn : 80 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ n ^ 2 < 121 * D 3 G := by
  refine ⟨G n, G_cliqueFree n, lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 121 (D_G n))⟩
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 16 ∧ n = 16 * m + r := ⟨n / 16, n % 16, Nat.mod_lt _ (by norm_num), by omega⟩
  have h : (16 * m + r) / 16 = m := by omega
  rw [h]
  have hm : 5 ≤ m := by omega
  nlinarith

/-- The Higman-Sims graph also contradicts the bound `3 n² / 256` reached by the Clebsch graph: if
`D 3 G ≤ c n²` for all triangle-free graphs, then `c ≥ 27 / 2000`. -/
theorem constant_ge (c : ℝ)
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → (D 3 G : ℝ) ≤ c * (n : ℝ) ^ 2) :
    27 / 2000 ≤ c := by
  have h1 := h 100 HS HS_cliqueFree
  have h2 : (135 : ℝ) ≤ D 3 HS := by exact_mod_cast D_HS
  norm_num at h1
  linarith

/-- Conjecture 2.1 is false. -/
theorem conjecture_false : ¬ Conjecture := by
  intro h
  have h1 := h 16 clebsch clebsch_cliqueFree
  rw [D_clebsch] at h1
  norm_num at h1

end D3
