import OMAStatements.S_arxiv_2609_28649
import Mathlib

open OMA.S_arxiv_2609_28649 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28649.main := by
  intro X h0 h1 hr
  have key : ∀ n ≥ 1, 0 ≤ X n ∧ 3 * X n ≤ X (n+1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨by linarith, ?_⟩
      have := hr 0; simp only [h0] at this; rw [this]; nlinarith
    | succ m hm ih =>
      obtain ⟨a, b⟩ := ih
      refine ⟨by linarith, ?_⟩
      rw [hr m]; nlinarith
  exact fun n hn => (key n hn).2
