import OMAStatements.S_oeis_a133787
import Mathlib

open OMA.S_oeis_a133787 in
theorem OMA.solution : type_of% @OMA.S_oeis_a133787.main := by
  intro n
  exact ⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩
