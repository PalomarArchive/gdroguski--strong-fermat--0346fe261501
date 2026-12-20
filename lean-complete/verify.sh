#!/bin/bash
# Dependencies and scope are described in README.md.
set -euo pipefail
cd "$(dirname "$0")"
python3 -EB provenance.py
python3 -EB verify_fifth.py
python3 -EB encode_fifth.py --check
python3 -EB generate_kernel.py --check
LEAN_NUM_THREADS="${JOBS:-4}" lake build AllPrimes Challenge
python3 -EB audit_kernel.py
if [[ "${EXTERNAL:-0}" == 1 ]]; then
    python3 -EB check.py --replay HeightResolved StrongFermat.verifiedHeight StrongFermat.polynomial_ge_eleven StrongFermat.ideal_ge_eleven StrongFermat.multiplicity_bound StrongFermat.all_of_five_seven
    python3 -EB check.py --replay PowerCases StrongFermat.small_pid StrongFermat.small_power_factor StrongFermat.unit_classes StrongFermat.unit_shape StrongFermat.kummer_one StrongFermat.four_factors StrongFermat.centers StrongFermat.deep_power StrongFermat.unmask_power StrongFermat.small_branches
    python3 -EB check.py --replay Assembly StrongFermat.classification_of_geometry StrongFermat.ideal_of_geometry StrongFermat.small_of_geometry StrongFermat.seed_of_input StrongFermat.curve_from_seed StrongFermat.descent_span StrongFermat.descend_by_pairing StrongFermat.rotation_linear StrongFermat.evaluation_classes StrongFermat.unit_from_counts
    python3 -EB check.py --replay Precision StrongFermat.rotation_expansion StrongFermat.rotSum_low StrongFermat.rotSum_boundary StrongFermat.rotSum_tail StrongFermat.variation_precision
    python3 -EB check.py --replay Evaluation StrongFermat.twice_delta_unit StrongFermat.evaluation_power
    python3 -EB check.py --replay Seven StrongFermat.seven StrongFermat.polynomial_ge_seven StrongFermat.ideal_ge_seven StrongFermat.seven_spectral_bound StrongFermat.seven_upper StrongFermat.Sieve.seven_lower
    python3 -EB check.py --replay BoundedFive StrongFermat.bounded_five StrongFermat.all_of_bounded_five StrongFermat.Five.global_bound StrongFermat.Five.five_upper StrongFermat.Five.archimedean StrongFermat.Five.rootJ
    python3 -EB check.py --replay FifthReduction StrongFermat.five_of_results StrongFermat.polynomial_of_results StrongFermat.ideal_of_results StrongFermat.residual_of_certificates StrongFermat.Certificate.Evidence.excludes StrongFermat.Certificate.split_sound StrongFermat.Certificate.nonsplit_sound StrongFermat.Certificate.root_sound StrongFermat.Certificate.local_sound
    python3 -EB replay_kernel.py
fi
