import OMAStatements.S_mo_266451

open OMA.S_mo_266451

theorem OMA.solution : type_of% @OMA.S_mo_266451.main := by
  rintro ⟨f, hf⟩
  obtain h₁ := hf [1] [-1]
  obtain h₂ := hf [0, 0] [-1]
  rw [show cohom [1] = cohom [0, 0] from by decide,
      show index (tensorDegrees [1] [-1]) = 1 from by decide] at h₁
  rw [show index (tensorDegrees [0, 0] [-1]) = 0 from by decide] at h₂
  omega
