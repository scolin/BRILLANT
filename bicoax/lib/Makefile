
# eBnotations.v

FILES=\
 Bchapter1.v\
 Bbasic.v\
 Binclusion_props.v\
 Bderived_constructs.v\
 Bderived_constructs_props.v\
 Brelations.v\
 Bfunctions.v\
 Membership_laws.v\
 Monotonicity_laws.v\
 Inclusion_laws.v\
 Equalities_inverse.v\
 Equalities_domain.v\
 Equalities_range.v\
 Equalities_composition.v\
 Equalities_identity.v\
 Equalities_domain_restriction.v\
 Equalities_domain_subtraction.v\
 Equalities_image.v\
 Equalities_overriding.v\
 Equalities_evaluation.v\
 Bcatalogue_props.v\
 Bchapter2.v\
 Bgeneralized_union_inter.v\
 Bfixpoints.v\
 Bfinite_subsets.v\
 Binfinite_subsets.v\
 Bnaturals_basics.v\
 Bnaturals_operators.v\
 Bnaturals_properties.v\
 Bnaturals.v\
 Bintegers.v\
 Bbools.v\
 Bsequences.v\
 Btrees.v\
 Blabelled_trees.v\
 Bbinary_trees.v\
 Bwell_founded.v\
 Bchapter3.v\
 Bmisc.v\
 Blib.v

#all: $(FILES:.v=.vo)
all: Blib.vo

-include Blib.depend

%.vo: %.v
	coqc $<

Blib.depend: $(FILES)
	coqdep $^ >$@

clean:
	-rm -f $(FILES:.v=.vo) Blib.depend

