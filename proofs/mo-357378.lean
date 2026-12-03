import OMAStatements.S_mo_357378

open OMA.S_mo_357378

theorem OMA.solution : type_of% @OMA.S_mo_357378.main := by
  refine ⟨fun a y _ => ?_, by decide⟩
  constructor <;> intro h
  · have : ((y : ℚ)) ^ 2 = (a : ℚ) ^ 3 + 3 * a := by exact_mod_cast (by linarith [h] : _)
    linarith
  · have : ((y : ℚ)) ^ 2 = (a : ℚ) ^ 3 + 3 * a := by linarith
    exact_mod_cast this
