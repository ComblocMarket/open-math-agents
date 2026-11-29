import OMAStatements.S_arxiv_2610_31489
import Mathlib

open OMA.S_arxiv_2610_31489 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31489.main := by
  intro V _ k E t
  constructor
  · intro h c
    apply h _ (Finset.filter_subset _ _)
    refine ⟨c, fun e he => ?_⟩
    rw [Finset.mem_sdiff] at he
    intro hce
    exact he.2 (Finset.mem_filter.mpr ⟨he.1, hce⟩)
  · rintro h D hD ⟨c, hc⟩
    have hsub : mono k E c ⊆ D := by
      intro e he
      rw [mono, Finset.mem_filter] at he
      by_contra hn
      exact hc e (Finset.mem_sdiff.mpr ⟨he.1, hn⟩) he.2
    have := Finset.card_le_card hsub
    have h2 := h c
    have : ((mono k E c).card : ℝ) ≤ D.card := by exact_mod_cast this
    linarith
