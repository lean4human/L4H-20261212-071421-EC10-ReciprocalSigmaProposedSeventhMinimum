import Target
import SigmaProof

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, ReciprocalSigma.seventhCandidate,
    ReciprocalSigma.primorial, ReciprocalSigma.sigmaSum, id_eq] using
    ReciprocalSigma.seventh_is_least
