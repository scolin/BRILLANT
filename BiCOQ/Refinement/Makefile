
# eBnotations.v

FILES=
FILES+=bool_choice.v
FILES+=choice_ref_guard.v
FILES+=choice_ref_pre.v
FILES+=choice_ref_try1.v
FILES+=choice_ref_try2.v
FILES+=choice_ref.v
FILES+=data_ref.v
FILES+=gen_ref_guard.v
FILES+=gen_ref_pre.v
FILES+=gen_ref.v
FILES+=relation_gen.v
FILES+=subset_gen.v


BASEFILES=$(FILES:.v=)

MODULE=Refinement

-include ../Make-coq.common

all: $(FILES:.v=.vo)

-include $(MODULE).depend

