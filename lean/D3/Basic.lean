import Mathlib

/-! # Deleting edges to make a graph `k`-partite

`D k G` is the smallest number of edges whose deletion makes `G` `k`-partite. It equals the smallest number of
monochromatic edges in a `k`-colouring (`D_le`, `exists_coloring`). -/

namespace D3

open Finset

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The minimum number of edges which can be deleted from `G` to make it `k`-partite. -/
noncomputable def D (k : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {m | ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable k ∧ (G.edgeSet \ H.edgeSet).ncard = m}

open Classical in
/-- Ordered pairs of adjacent vertices with the same colour: twice the number of monochromatic edges. -/
noncomputable def mono2 {k : ℕ} (G : SimpleGraph V) (c : V → Fin k) : ℕ :=
  ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0

theorem mono2_def {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin k) :
    mono2 G c = ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 := by
  unfold mono2
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr

/-- The monochromatic edges as a graph. -/
def monoGraph {k : ℕ} (G : SimpleGraph V) (c : V → Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem mono2_eq {k : ℕ} (G : SimpleGraph V) (c : V → Fin k) :
    mono2 G c = 2 * (monoGraph G c).edgeSet.ncard := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold mono2
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Every colouring gives an upper bound for `D`. -/
theorem D_le {k : ℕ} (G : SimpleGraph V) (c : V → Fin k) : 2 * D k G ≤ mono2 G c := by
  classical
  rw [mono2_eq]
  refine Nat.mul_le_mul_left 2 (Nat.sInf_le ⟨G \ monoGraph G c, sdiff_le, ⟨⟨c, ?_⟩⟩, ?_⟩)
  · intro u v h hc
    rw [SimpleGraph.sdiff_adj] at h
    exact h.2 ⟨h.1, hc⟩
  · congr 1
    ext e
    induction e with
    | _ u v => simp [monoGraph]

/-- Some colouring attains `D`. -/
theorem exists_coloring {k : ℕ} (hk : 0 < k) (G : SimpleGraph V) :
    ∃ c : V → Fin k, mono2 G c ≤ 2 * D k G := by
  classical
  have hne : {m | ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable k ∧ (G.edgeSet \ H.edgeSet).ncard = m}.Nonempty :=
    ⟨_, ⊥, bot_le, ⟨⟨fun _ => ⟨0, hk⟩, fun h => (h : False).elim⟩⟩, rfl⟩
  obtain ⟨H, _, ⟨c⟩, hm⟩ := Nat.sInf_mem hne
  refine ⟨c, ?_⟩
  rw [mono2_eq]
  refine Nat.mul_le_mul_left 2 ?_
  change _ ≤ sInf _
  rw [← hm]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro e
  induction e with
  | _ u v =>
    intro h
    exact ⟨h.1, fun hH => c.valid hH h.2⟩

theorem le_D {k m : ℕ} (hk : 0 < k) (G : SimpleGraph V) (h : ∀ c : V → Fin k, 2 * m ≤ mono2 G c) :
    m ≤ D k G := by
  obtain ⟨c, hc⟩ := exists_coloring hk G
  have := h c
  omega

/-- An induced subgraph needs at most as many deletions. -/
theorem D_comap_le {k : ℕ} (hk : 0 < k) (G : SimpleGraph W) (f : V ↪ W) : D k (G.comap f) ≤ D k G := by
  classical
  refine le_D hk G fun c => (D_le (G.comap f) (c ∘ f)).trans ?_
  unfold mono2
  calc _ = ∑ u ∈ univ.map f, ∑ v ∈ univ.map f, if G.Adj u v ∧ c u = c v then 1 else 0 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ u ∈ univ.map f, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The balanced blow-up: every vertex becomes `m` independent vertices. -/
def blowup (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × Fin m) := G.comap Prod.fst

omit [Fintype V] [Fintype W] in
/-- Pulling back along any map (in particular blowing up) keeps a graph triangle-free. -/
theorem cliqueFree_comap {G : SimpleGraph W} (h : G.CliqueFree 3) (f : V → W) : (G.comap f).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact h {f a, f b, f c} (SimpleGraph.is3Clique_iff.2 ⟨f a, f b, f c, hab, hac, hbc, rfl⟩)

/-- Averaging over all ways to choose one vertex in every class. -/
theorem sum_choice [DecidableEq V] (m : ℕ) [NeZero m] {u v : V} (huv : u ≠ v) (g : Fin m → Fin m → ℕ) :
    m ^ 2 * ∑ f : V → Fin m, g (f u) (f v) = Fintype.card (V → Fin m) * ∑ i, ∑ j, g i j := by
  have shift (i j : Fin m) : ∑ f : V → Fin m, g (f u) (f v) = ∑ f : V → Fin m, g (f u + i) (f v + j) := by
    refine (Equiv.sum_comp (Equiv.addRight (Pi.single u i + Pi.single v j : V → Fin m)) _).symm.trans ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [huv, huv.symm]
  calc m ^ 2 * ∑ f : V → Fin m, g (f u) (f v)
      = ∑ _i : Fin m, ∑ _j : Fin m, ∑ f : V → Fin m, g (f u) (f v) := by
        simp [pow_two, mul_assoc]
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ f : V → Fin m, g (f u + i) (f v + j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => shift i j
    _ = ∑ f : V → Fin m, ∑ i : Fin m, ∑ j : Fin m, g (f u + i) (f v + j) := by
        rw [Finset.sum_comm (s := (univ : Finset (V → Fin m)))]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ _f : V → Fin m, ∑ i, ∑ j, g i j := by
        refine Finset.sum_congr rfl fun f _ => ?_
        exact (Equiv.sum_comp (Equiv.addLeft (f u)) fun i => ∑ j, g i (f v + j)).trans
          (Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addLeft (f v)) (g i))
    _ = _ := by simp

/-- `D k (G[m]) = m² · D k G`. -/
theorem D_blowup {k : ℕ} (hk : 0 < k) (G : SimpleGraph V) (m : ℕ) :
    D k (blowup G m) = m ^ 2 * D k G := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨c, _⟩ := exists_coloring hk G
    have := D_le (blowup G 0) (fun p => c p.1)
    simp only [mono2, Finset.univ_eq_empty, Finset.sum_empty] at this
    omega
  have : NeZero m := ⟨hm.ne'⟩
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_coloring hk G
    have h1 := D_le (blowup G m) (fun p => c p.1)
    have h2 : mono2 (blowup G m) (fun p => c p.1) = m ^ 2 * mono2 G c := by
      unfold mono2 blowup
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, SimpleGraph.comap_adj]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj u v ∧ c u = c v
      · simp [h, pow_two]
      · simp [h]
    have := Nat.mul_le_mul_left (m ^ 2) hc
    rw [h2] at h1
    linarith
  · refine le_D hk _ fun c => ?_
    set N := Fintype.card (V → Fin m) with hN
    have hNpos : 0 < N := Fintype.card_pos
    have key : m ^ 2 * ∑ f : V → Fin m, mono2 G (fun v => c (v, f v)) = N * mono2 (blowup G m) c := by
      have e1 : ∑ f : V → Fin m, mono2 G (fun v => c (v, f v))
          = ∑ u, ∑ v, ∑ f : V → Fin m, if G.Adj u v ∧ c (u, f u) = c (v, f v) then 1 else 0 := by
        unfold mono2
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      have e2 : mono2 (blowup G m) c
          = ∑ u, ∑ v, ∑ i : Fin m, ∑ j : Fin m, if G.Adj u v ∧ c (u, i) = c (v, j) then 1 else 0 := by
        simp only [mono2, blowup, SimpleGraph.comap_adj, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [e1, e2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : G.Adj u v
      · exact sum_choice m huv.ne fun i j => if G.Adj u v ∧ c (u, i) = c (v, j) then 1 else 0
      · simp [huv]
    have low : N * (2 * D k G) ≤ ∑ f : V → Fin m, mono2 G (fun v => c (v, f v)) := by
      rw [hN, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_le_sum fun f _ => D_le G _
    have := Nat.mul_le_mul_left (m ^ 2) low
    rw [key] at this
    refine Nat.le_of_mul_le_mul_left (c := N) ?_ hNpos
    linarith

end D3
