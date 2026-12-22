import Mathlib

/-! # The finite search for the Clebsch graph, evaluated by the kernel -/

namespace D3

/-- Adjacency in the Clebsch graph on `{0,…,15}` (binary vectors of length four): the difference is one of
`1, 2, 4, 8, 15`. -/
def adjN (i j : ℕ) : Bool :=
  let d := i ^^^ j
  d == 1 || d == 2 || d == 4 || d == 8 || d == 15

/-- Vertices below `n` with colour `x` in the list `L` (`L` is the list of colours of `n-1, …, 0`) that are
adjacent to `v`. -/
def cnt (v x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: L => (if adjN v L.length && y == x then 1 else 0) + cnt v x L

/-- Monochromatic edges of a list of colours. -/
def eC : List ℕ → ℕ
  | [] => 0
  | x :: L => cnt L.length x L + eC L

/-- Search over all ways to extend the list `L` (with `e` monochromatic edges) by `n` colours; a branch is closed as
soon as there are three monochromatic edges. -/
def go : ℕ → List ℕ → ℕ → Bool
  | 0, _, e => decide (3 ≤ e)
  | n + 1, L, e => decide (3 ≤ e) ||
      (go n (0 :: L) (cnt L.length 0 L + e) && go n (1 :: L) (cnt L.length 1 L + e) &&
        go n (2 :: L) (cnt L.length 2 L + e))

theorem go_step {n : ℕ} {L : List ℕ} {e : ℕ} (h0 : go n (0 :: L) (cnt L.length 0 L + e) = true)
    (h1 : go n (1 :: L) (cnt L.length 1 L + e) = true) (h2 : go n (2 :: L) (cnt L.length 2 L + e) = true) :
    go (n + 1) L e = true := by
  rw [go, h0, h1, h2]; simp

/-! The search is split by the colours of the vertices 0 and 1, which keeps the memory use low. -/

private theorem p00 : go 14 [0, 0] 1 = true := by decide +kernel
private theorem p01 : go 14 [1, 0] 0 = true := by decide +kernel
private theorem p02 : go 14 [2, 0] 0 = true := by decide +kernel
private theorem p10 : go 14 [0, 1] 0 = true := by decide +kernel
private theorem p11 : go 14 [1, 1] 1 = true := by decide +kernel
private theorem p12 : go 14 [2, 1] 0 = true := by decide +kernel
private theorem p20 : go 14 [0, 2] 0 = true := by decide +kernel
private theorem p21 : go 14 [1, 2] 0 = true := by decide +kernel
private theorem p22 : go 14 [2, 2] 1 = true := by decide +kernel

theorem go_true : go 16 [] 0 = true :=
  go_step (go_step p00 p01 p02) (go_step p10 p11 p12) (go_step p20 p21 p22)

end D3
