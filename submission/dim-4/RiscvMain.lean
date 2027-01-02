import DeterministicCertificate
import RiscvArtifact
import Submission.Dim4Fast

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 4

def cycleBound : Nat := 12

def spaceBound : Nat := 4288

def gammaNumerator : Nat := 262141500001430526

def gammaDenominator : Nat := 1000000000000

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Dim4Fast.image by rfl]
    exact Dim4Fast.run basis hk hkp hpn (le_refl 12) input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
