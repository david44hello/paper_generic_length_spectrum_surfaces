-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum

/-!
# Public Axiom Audit for Generic Length Spectrum Rigidity (version 2)

Checks types and prints kernel dependency lists for the headline theorems
of `GenericLengthSpectrum`. Every declaration depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

#check @GenericLengthSpectrum.existsUnique_length_preserving_map
#print axioms GenericLengthSpectrum.existsUnique_length_preserving_map

#check @GenericLengthSpectrum.theorem_main_from_core
#print axioms GenericLengthSpectrum.theorem_main_from_core

#check @GenericLengthSpectrum.theorem_smooth_from_core
#print axioms GenericLengthSpectrum.theorem_smooth_from_core

#check @GenericLengthSpectrum.high_degree_decay
#print axioms GenericLengthSpectrum.high_degree_decay

#check @GenericLengthSpectrum.stability_interpolation
#print axioms GenericLengthSpectrum.stability_interpolation

#check @GenericLengthSpectrum.close_part_a
#print axioms GenericLengthSpectrum.close_part_a

#check @GenericLengthSpectrum.close_part_b_absorption
#print axioms GenericLengthSpectrum.close_part_b_absorption

#check @GenericLengthSpectrum.dyadic_cauchy_limit
#print axioms GenericLengthSpectrum.dyadic_cauchy_limit

#check @GenericLengthSpectrum.subgroup_eq_top_of_finiteIndex_meets_conjugacy
#print axioms GenericLengthSpectrum.subgroup_eq_top_of_finiteIndex_meets_conjugacy

#check @GenericLengthSpectrum.surface_first_or_second_kind
#print axioms GenericLengthSpectrum.surface_first_or_second_kind

#check @GenericLengthSpectrum.map_theorem_isomorphism
#print axioms GenericLengthSpectrum.map_theorem_isomorphism

#check @GenericLengthSpectrum.hd_dichotomy_case_r_ge_2
#print axioms GenericLengthSpectrum.hd_dichotomy_case_r_ge_2

#check @GenericLengthSpectrum.hd_dichotomy_case_r_eq_1
#print axioms GenericLengthSpectrum.hd_dichotomy_case_r_eq_1

#check @GenericLengthSpectrum.hd_choice_pressure_selection
#print axioms GenericLengthSpectrum.hd_choice_pressure_selection

#check @GenericLengthSpectrum.pliss_exists_good_time
#print axioms GenericLengthSpectrum.pliss_exists_good_time

#check @GenericLengthSpectrum.hullLadder_termination_and_contraction
#print axioms GenericLengthSpectrum.hullLadder_termination_and_contraction

#check @GenericLengthSpectrum.focal_time_constant_of_complement_connected
#print axioms GenericLengthSpectrum.focal_time_constant_of_complement_connected

#check @GenericLengthSpectrum.spherical_jacobian_ae_eq_one
#print axioms GenericLengthSpectrum.spherical_jacobian_ae_eq_one

#check @GenericLengthSpectrum.spherical_jacobian_eq_one_everywhere
#print axioms GenericLengthSpectrum.spherical_jacobian_eq_one_everywhere
