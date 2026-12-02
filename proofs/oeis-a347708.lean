import OMAStatements.S_oeis_a347708
import Mathlib

open OMA.S_oeis_a347708

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347708.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  rw [show a 3 = 1 from by decide +kernel, show A347460 3 = 1 from by decide +kernel,
      show A038548 3 = 1 from by decide +kernel, show A072670 3 = 1 from by decide +kernel] at h3
  norm_num at h3
