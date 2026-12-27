(* ========================================================================= *)
(* Root-entry calculations in the unitriangular group: extensionality by     *)
(* entries (ABC_DECODER_ENTRY_EXT), the multiplication law on entries        *)
(* (ABC_DECODER_ENTRY_MUL), transvections (entries, sums of parameters,      *)
(* inverses, images under ring homomorphisms), the same for the elementary   *)
(* moves abc_decoder_simple r s i x, the entries and the images of the       *)
(* central translations abc_decoder_central r s x, and the centrality of the *)
(* central translations (ABC_DECODER_CENTRAL_COMM).                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_decoder_group_defs.ml: the group is abc_decoder_g s r     *)
(*   with group_id, group_mul, group_inv; roots are pairs; the sum in        *)
(*   ABC_DECODER_ENTRY_MUL is over the set abc_decoder_root_mid rt.          *)
(* - The image of a matrix under a ring homomorphism f is                    *)
(*   oai_linear_algebra_unitriangular_map f (s + 1) of                       *)
(*   ABC/oai_linear_algebra_unitriangular_basic.ml; the statements on the    *)
(*   images of transvections have the hypothesis ring_homomorphism(r,r') f.  *)
(* - ABC_DECODER_ROOT_MAT_ELEM is the entry formula of the transvection      *)
(*   1 + x E_ij (the elements of the group are matrices).                    *)
(* - The typing is explicit: matrices in group_carrier(abc_decoder_g s r),   *)
(*   roots in abc_decoder_root s, parameters in ring_carrier r, i < s for    *)
(*   abc_decoder_simple r s i x, ~(s = 0) for abc_decoder_central r s x.     *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 26 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_decoder_root.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Entries.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ENTRY_IN_CARRIER = prove
 (`!(r:A ring) s g rt.
        g IN group_carrier(abc_decoder_g s r) /\ rt IN abc_decoder_root s
        ==> abc_decoder_entry g rt IN ring_carrier r`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_entry;
              abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
              oai_linear_algebra_unitriangular; IN_ELIM_THM; IN_RMATRIX] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ABC_DECODER_ENTRY_EXT = prove
 (`!(r:A ring) s g h.
        g IN group_carrier(abc_decoder_g s r) /\
        h IN group_carrier(abc_decoder_g s r) /\
        (!rt. rt IN abc_decoder_root s
              ==> abc_decoder_entry g rt = abc_decoder_entry h rt)
        ==> g = h`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT_LT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s + 1`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_decoder_g;
                              OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(i:num,j:num)`) THEN
  REWRITE_TAC[IN_ABC_DECODER_ROOT; abc_decoder_entry] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ABC_DECODER_ENTRY_OF_ENTRY = prove
 (`!(r:A ring) s f rt.
        rt IN abc_decoder_root s
        ==> abc_decoder_entry (abc_decoder_g_of_entry r s f) rt = f rt`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_entry;
              abc_decoder_g_of_entry] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_OF_UPPER_APPLY]);;

let ABC_DECODER_ENTRY_MAP = prove
 (`!(f:A->B) s g rt.
        rt IN abc_decoder_root s
        ==> abc_decoder_entry (oai_linear_algebra_unitriangular_map f (s + 1) g)
                              rt =
            f (abc_decoder_entry g rt)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_entry] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP_APPLY]);;

let ABC_DECODER_ENTRY_ONE = prove
 (`!(r:A ring) s rt.
        rt IN abc_decoder_root s
        ==> abc_decoder_entry (group_id(abc_decoder_g s r)) rt = ring_0 r`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_entry;
              abc_decoder_g] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ONE_APPLY_NE]);;

let ABC_DECODER_ENTRY_MUL = prove
 (`!(r:A ring) s g h rt.
        g IN group_carrier(abc_decoder_g s r) /\
        h IN group_carrier(abc_decoder_g s r) /\
        rt IN abc_decoder_root s
        ==> abc_decoder_entry (group_mul(abc_decoder_g s r) g h) rt =
            ring_add r (ring_add r (abc_decoder_entry g rt)
                                   (abc_decoder_entry h rt))
              (ring_sum r (abc_decoder_root_mid rt)
                 (\k. ring_mul r
                        (abc_decoder_entry g (abc_decoder_root_left rt k))
                        (abc_decoder_entry h (abc_decoder_root_right rt k))))`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:num`; `g:num->num->A`; `h:num->num->A`;
                       `i:num`; `j:num`] THEN
  REWRITE_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
              oai_linear_algebra_unitriangular; IN_ELIM_THM; IN_RMATRIX] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC)
                       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "gc")))
                    (CONJUNCTS_THEN2 (LABEL_TAC "gd") (LABEL_TAC "gl")))
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC)
                         (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "hc")))
                      (CONJUNCTS_THEN2 (LABEL_TAC "hd") (LABEL_TAC "hl")))
     STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[abc_decoder_entry; abc_decoder_root_mid; abc_decoder_root_left;
              abc_decoder_root_right] THEN
  SUBGOAL_THEN `i < s + 1 /\ j < s + 1` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_ELIM_THM; ASSUME `i < s + 1`;
           ASSUME `j < s + 1`] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\k. ring_mul r ((g:num->num->A) i k) ((h:num->num->A) k j)`;
                 `{k:num | i <= k /\ k <= j}`; `{k:num | k < s + 1}`]
                RING_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `{k:num | i <= k /\ k <= j} = i INSERT j INSERT {k | i < k /\ k < j}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {k:num | i < k /\ k < j}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{k:num | k < j}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:num->num->A) i j IN ring_carrier r /\
    (h:num->num->A) i j IN ring_carrier r /\
    g i i = ring_1 r /\ h j j = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(i:num = j)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT;
    ASSUME `FINITE {k:num | i < k /\ k < j}`; IN_INSERT; IN_ELIM_THM; LT_REFL;
    ASSUME `(g:num->num->A) i i = ring_1 r`;
    ASSUME `(h:num->num->A) j j = ring_1 r`; ASSUME `~(i:num = j)`;
    MATCH_MP RING_MUL_LID (ASSUME `(h:num->num->A) i j IN ring_carrier r`);
    MATCH_MP RING_MUL_RID (ASSUME `(g:num->num->A) i j IN ring_carrier r`);
    ASSUME `(h:num->num->A) i j IN ring_carrier r`;
    ASSUME `(g:num->num->A) i j IN ring_carrier r`] THEN
  W(MATCH_MP_TAC o RING_RULE o snd) THEN
  ASM_REWRITE_TAC[RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Transvections.                                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ROOT_MAT_ELEM = prove
 (`!(r:A ring) s rt x i j.
        i < s + 1 /\ j < s + 1
        ==> abc_decoder_root_elem r s rt x i j =
            if i = j then ring_1 r
            else if i = FST rt /\ j = SND rt then x else ring_0 r`,
  SIMP_TAC[abc_decoder_root_elem; RESTRICTION; IN_ELIM_THM]);;

let ABC_DECODER_ROOT_ENTRY_ELEM = prove
 (`!(r:A ring) s rt x t.
        rt IN abc_decoder_root s /\ t IN abc_decoder_root s
        ==> abc_decoder_entry (abc_decoder_root_elem r s rt x) t =
            if rt = t then x else ring_0 r`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_entry] THEN
  ASM_SMT_TAC[ABC_DECODER_ROOT_MAT_ELEM]);;

let ABC_DECODER_ROOT_ELEM_ZERO = prove
 (`!(r:A ring) s rt.
        rt IN abc_decoder_root s
        ==> abc_decoder_root_elem r s rt (ring_0 r) =
            group_id(abc_decoder_g s r)`,
  REWRITE_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
              abc_decoder_root_elem; rmatrix_1; COND_ID]);;

let ABC_DECODER_ROOT_ELEM_ADD = prove
 (`!(r:A ring) s rt x y.
        rt IN abc_decoder_root s /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> abc_decoder_root_elem r s rt (ring_add r x y) =
            group_mul(abc_decoder_g s r) (abc_decoder_root_elem r s rt x)
                                         (abc_decoder_root_elem r s rt y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ENTRY_EXT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:num`] THEN
  ASM_SIMP_TAC[ABC_DECODER_ROOT_ELEM_IN; RING_ADD; GROUP_MUL] THEN
  X_GEN_TAC `t:num#num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_MUL; ABC_DECODER_ROOT_ELEM_IN;
               ABC_DECODER_ROOT_ENTRY_ELEM; ABC_DECODER_ROOT_LEFT_IN;
               ABC_DECODER_ROOT_RIGHT_IN] THEN
  ASM_SMT_TAC[RING_SUM_EQ_0; IN_ABC_DECODER_ROOT; abc_decoder_root_left;
    abc_decoder_root_right; RING_MUL_LZERO; RING_MUL_RZERO; RING_0;
    RING_ADD_RZERO; RING_ADD]);;

let ABC_DECODER_ROOT_ELEM_NEG = prove
 (`!(r:A ring) s rt x.
        rt IN abc_decoder_root s /\ x IN ring_carrier r
        ==> abc_decoder_root_elem r s rt (ring_neg r x) =
            group_inv(abc_decoder_g s r) (abc_decoder_root_elem r s rt x)`,
  ASM_SMT_TAC[GROUP_LINV_UNIQUE; ABC_DECODER_ROOT_ELEM_IN; RING_NEG;
    ABC_DECODER_ROOT_ELEM_ADD; RING_ADD_RNEG; ABC_DECODER_ROOT_ELEM_ZERO]);;

let ABC_DECODER_ROOT_MAP_ELEM = prove
 (`!(r:A ring) (r':B ring) f s rt x.
        ring_homomorphism(r,r') f /\ rt IN abc_decoder_root s /\
        x IN ring_carrier r
        ==> oai_linear_algebra_unitriangular_map f (s + 1)
              (abc_decoder_root_elem r s rt x) =
            abc_decoder_root_elem r' s rt (f x)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[oai_linear_algebra_unitriangular_map; rmatrix_map;
    abc_decoder_root_elem; RMATRIX_RESTRICTION_EQ; RESTRICTION;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

(* ------------------------------------------------------------------------- *)
(* Elementary moves.                                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ENTRY_SIMPLE = prove
 (`!(r:A ring) s i x t.
        i < s /\ t IN abc_decoder_root s
        ==> abc_decoder_entry (abc_decoder_simple r s i x) t =
            if abc_decoder_root_simple i = t then x else ring_0 r`,
  ASM_SMT_TAC[abc_decoder_simple; ABC_DECODER_ROOT_ENTRY_ELEM;
    ABC_DECODER_ROOT_SIMPLE_IN]);;

let ABC_DECODER_SIMPLE_ZERO = prove
 (`!(r:A ring) s i.
        i < s
        ==> abc_decoder_simple r s i (ring_0 r) = group_id(abc_decoder_g s r)`,
  ASM_SMT_TAC[abc_decoder_simple; ABC_DECODER_ROOT_ELEM_ZERO;
    ABC_DECODER_ROOT_SIMPLE_IN]);;

let ABC_DECODER_SIMPLE_ADD = prove
 (`!(r:A ring) s i x y.
        i < s /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> abc_decoder_simple r s i (ring_add r x y) =
            group_mul(abc_decoder_g s r) (abc_decoder_simple r s i x)
                                         (abc_decoder_simple r s i y)`,
  ASM_SMT_TAC[abc_decoder_simple; ABC_DECODER_ROOT_ELEM_ADD;
    ABC_DECODER_ROOT_SIMPLE_IN]);;

let ABC_DECODER_SIMPLE_NEG = prove
 (`!(r:A ring) s i x.
        i < s /\ x IN ring_carrier r
        ==> abc_decoder_simple r s i (ring_neg r x) =
            group_inv(abc_decoder_g s r) (abc_decoder_simple r s i x)`,
  ASM_SMT_TAC[abc_decoder_simple; ABC_DECODER_ROOT_ELEM_NEG;
    ABC_DECODER_ROOT_SIMPLE_IN]);;

let ABC_DECODER_MAP_SIMPLE = prove
 (`!(r:A ring) (r':B ring) f s i x.
        ring_homomorphism(r,r') f /\ i < s /\ x IN ring_carrier r
        ==> oai_linear_algebra_unitriangular_map f (s + 1)
              (abc_decoder_simple r s i x) =
            abc_decoder_simple r' s i (f x)`,
  ASM_SMT_TAC[abc_decoder_simple; ABC_DECODER_ROOT_MAP_ELEM;
    ABC_DECODER_ROOT_SIMPLE_IN]);;

(* ------------------------------------------------------------------------- *)
(* Central translations.                                                     *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ENTRY_CENTRAL = prove
 (`!(r:A ring) s x t.
        ~(s = 0) /\ t IN abc_decoder_root s
        ==> abc_decoder_entry (abc_decoder_central r s x) t =
            if abc_decoder_root_top s = t then x else ring_0 r`,
  ASM_SMT_TAC[abc_decoder_central; ABC_DECODER_ROOT_ENTRY_ELEM;
    ABC_DECODER_ROOT_TOP_IN]);;

let ABC_DECODER_MAP_CENTRAL = prove
 (`!(r:A ring) (r':B ring) f s x.
        ring_homomorphism(r,r') f /\ ~(s = 0) /\ x IN ring_carrier r
        ==> oai_linear_algebra_unitriangular_map f (s + 1)
              (abc_decoder_central r s x) =
            abc_decoder_central r' s (f x)`,
  ASM_SMT_TAC[abc_decoder_central; ABC_DECODER_ROOT_MAP_ELEM;
    ABC_DECODER_ROOT_TOP_IN]);;

let ABC_DECODER_ENTRY_CENTRAL_MUL = prove
 (`!(r:A ring) s x g t.
        ~(s = 0) /\ x IN ring_carrier r /\
        g IN group_carrier(abc_decoder_g s r) /\ t IN abc_decoder_root s
        ==> abc_decoder_entry
              (group_mul(abc_decoder_g s r) (abc_decoder_central r s x) g) t =
            ring_add r (if abc_decoder_root_top s = t then x else ring_0 r)
                       (abc_decoder_entry g t)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_MUL; ABC_DECODER_CENTRAL_IN;
               ABC_DECODER_ENTRY_CENTRAL; ABC_DECODER_ROOT_LEFT_IN] THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b c:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                c IN ring_carrier r /\ c = ring_0 r
                ==> ring_add r (ring_add r a b) c = ring_add r a b`) THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_IN_CARRIER; RING_SUM] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(abc_decoder_root_top s = abc_decoder_root_left t k)`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `k IN abc_decoder_root_mid t` THEN
    UNDISCH_TAC `t IN abc_decoder_root s` THEN
    SPEC_TAC(`t:num#num`,`t:num#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_root_top;
                abc_decoder_root_left; abc_decoder_root_mid; IN_ELIM_THM;
                PAIR_EQ] THEN
    ARITH_TAC;
    ASM_SMT_TAC[RING_MUL_LZERO; ABC_DECODER_ENTRY_IN_CARRIER;
      ABC_DECODER_ROOT_RIGHT_IN]]);;

let ABC_DECODER_ENTRY_MUL_CENTRAL = prove
 (`!(r:A ring) s x g t.
        ~(s = 0) /\ x IN ring_carrier r /\
        g IN group_carrier(abc_decoder_g s r) /\ t IN abc_decoder_root s
        ==> abc_decoder_entry
              (group_mul(abc_decoder_g s r) g (abc_decoder_central r s x)) t =
            ring_add r (abc_decoder_entry g t)
                       (if abc_decoder_root_top s = t then x else ring_0 r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_MUL; ABC_DECODER_CENTRAL_IN;
               ABC_DECODER_ENTRY_CENTRAL; ABC_DECODER_ROOT_RIGHT_IN] THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b c:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                c IN ring_carrier r /\ c = ring_0 r
                ==> ring_add r (ring_add r a b) c = ring_add r a b`) THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_IN_CARRIER; RING_SUM] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(abc_decoder_root_top s = abc_decoder_root_right t k)`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `k IN abc_decoder_root_mid t` THEN
    UNDISCH_TAC `t IN abc_decoder_root s` THEN
    SPEC_TAC(`t:num#num`,`t:num#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_root_top;
                abc_decoder_root_right; abc_decoder_root_mid; IN_ELIM_THM;
                PAIR_EQ] THEN
    ARITH_TAC;
    ASM_SMT_TAC[RING_MUL_RZERO; ABC_DECODER_ENTRY_IN_CARRIER;
      ABC_DECODER_ROOT_LEFT_IN]]);;

let ABC_DECODER_CENTRAL_COMM = prove
 (`!(r:A ring) s x g.
        ~(s = 0) /\ x IN ring_carrier r /\
        g IN group_carrier(abc_decoder_g s r)
        ==> group_mul(abc_decoder_g s r) (abc_decoder_central r s x) g =
            group_mul(abc_decoder_g s r) g (abc_decoder_central r s x)`,
  ASM_SMT_TAC[ABC_DECODER_ENTRY_EXT; GROUP_MUL; ABC_DECODER_CENTRAL_IN;
    ABC_DECODER_ENTRY_CENTRAL_MUL; ABC_DECODER_ENTRY_MUL_CENTRAL; RING_ADD_SYM;
    ABC_DECODER_ENTRY_IN_CARRIER; RING_0]);;
