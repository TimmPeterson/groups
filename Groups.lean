import Theorems

-- Check the complete dependencies of each result on every clean build.
/-- info: 'Module.Projective.free_of_isFreeGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Module.Projective.free_of_isFreeGroup

/-- info: 'exists_nonfree_metabelian_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_nonfree_metabelian_retract

/-- info: 'exists_projective_nonfree_metabelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_projective_nonfree_metabelian
