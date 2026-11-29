import OMAStatements.S_arxiv_2608_27283
import Mathlib

open OMA.S_arxiv_2608_27283 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27283.main := by
  intro R _ W
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two]; ring
