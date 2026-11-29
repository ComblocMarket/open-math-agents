import OMAStatements.S_mo_462837
import Mathlib

open OMA.S_mo_462837 in
theorem OMA.solution : type_of% @OMA.S_mo_462837.main := by
  intro t ht
  have key : ∀ p : ℂ × ℂ, fiberEquation t p →
      coordinate t p * (2*t^2*p.2 + 1 - 2*t*p.1) = 1 := by
    rintro ⟨x, y⟩ h
    simp only [fiberEquation, coordinate] at h ⊢
    linear_combination (-4 * t^2) * h
  refine ⟨fun p hp h0 => ?_, fun z hz => ?_⟩
  · have := key p hp
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · refine ⟨((z - z⁻¹)/(4*t), ((z + z⁻¹)/2 - 1)/(2*t^2)), ⟨?_, ?_⟩, ?_⟩
    · simp only [fiberEquation]
      field_simp
      ring
    · simp only [coordinate]
      field_simp
      ring
    · rintro ⟨x, y⟩ ⟨hf, hc⟩
      have k := key (x, y) hf
      simp only [coordinate] at hc k
      rw [hc] at k
      have hc' : 2*t^2*y + 1 - 2*t*x = z⁻¹ := by
        field_simp; linear_combination k
      have ex : x = (z - z⁻¹)/(4*t) := by
        rw [eq_div_iff (by simpa using ht)]
        linear_combination hc - hc'
      have ey : y = ((z + z⁻¹)/2 - 1)/(2*t^2) := by
        rw [eq_div_iff (by simpa using ht)]
        linear_combination (hc + hc')/2
      rw [ex, ey]

