import OMAStatements.S_arxiv_2611_09425
import Mathlib

open OMA.S_arxiv_2611_09425 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09425.main := by
  intro S T _ _ f hS hT
  refine ⟨fun h => hS.1 (AddSubmonoid.mem_inf.mp h).1, fun s hs hs0 => ?_⟩
  rw [AddSubmonoid.mem_inf] at hs ⊢
  exact ⟨hS.2 s hs.1 hs0, hT.2 s hs.2 hs0⟩
