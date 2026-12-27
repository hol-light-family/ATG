(* ------------------------------------------------------------------------- *)
(* Interface of the local separator certificate: arcs of cluster graphs,     *)
(* sparse maps (minors have few arcs), the number of crossing darts of a     *)
(* labelling, the separator specification tr_tensor_diagonal_cut, separator  *)
(* schemes (labels unique and certified by radius one tests), and the        *)
(* related name and sum schemes. (The existence of such schemes for all      *)
(* parameters is stated by the theorems                                      *)
(* TR_TENSOR_DIAGONAL_HAS_SEPARATOR_ASSEMBLY_STEP in                         *)
(* Tensor/tr_tensor_diagonal_separator_construction.ml (separator schemes)   *)
(* and TR_TENSOR_DIAGONAL_HAS_NAMES_ASSEMBLY_STEP in                         *)
(* Tensor/tr_tensor_diagonal_separator_tree.ml (name and sum schemes); no    *)
(* proposition names it.)                                                    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_map.ml):               *)
(* - tr_tensor_diagonal_map_sparse quantifies over cluster labellings        *)
(*   p:A->num (any finite label type injects into num) and finite cluster    *)
(*   sets s of numbers. The form for labels of any type:                     *)
(*   TR_TENSOR_DIAGONAL_MAP_SPARSE_ANY.                                      *)
(* - tr_tensor_diagonal_map_arcs, tr_tensor_diagonal_map_cross and           *)
(*   tr_tensor_diagonal_cut take the vertex set V; darts are the darts of    *)
(*   V. The conditions of tr_tensor_diagonal_cut are conjuncts quantified    *)
(*   over V (the size of a fibre is CARD of the fibre in V).                 *)
(* - TR_TENSOR_DIAGONAL_MAP_CARD_RANGE_LE_CROSS_ADD_ONE assumes              *)
(*   tr_tensor_diagonal_map V G (paths must stay in V).                      *)
(* - Separator schemes, name schemes and sum schemes are define_type         *)
(*   records polymorphic in the alphabet type, with the alphabet as a        *)
(*   finite set and validity predicates                                      *)
(*   tr_tensor_diagonal_sep_scheme M a K S, tr_tensor_diagonal_name_scheme M *)
(*   N and tr_tensor_diagonal_sum_scheme M B S. Labels are pairs (name,      *)
(*   code) of type num#B; environments are those of                          *)
(*   Tensor/tr_tensor_diagonal_map.ml (pairs (self, neighbours)). Names and  *)
(*   keys are numbers below M.                                               *)
(* - The conjuncts of the validity predicates quantify over finite vertex    *)
(*   sets of numbers. The forms for vertex sets of any type: the theorems    *)
(*   ending in _ANY (TR_TENSOR_DIAGONAL_SEP_SCHEME_VALID_ANY, _CUT_ANY,      *)
(*   TR_TENSOR_DIAGONAL_NAME_SCHEME_VALID_ANY, _SOUND_ANY, _ROOTED_ANY,      *)
(*   TR_TENSOR_DIAGONAL_SUM_SCHEME_VALID_ANY, _SOUND_ANY).                   *)
(* - Existential uniqueness of a labelling of V with values in the alphabet  *)
(*   is tr_tensor_diagonal_unique_labelling V X P: some labelling with       *)
(*   values in X satisfies P, and any two such agree on V.                   *)
(* - TR_TENSOR_DIAGONAL_HAS_SEPARATOR_ASSEMBLY_STEP and                      *)
(*   TR_TENSOR_DIAGONAL_HAS_NAMES_ASSEMBLY_STEP ask for schemes with         *)
(*   alphabets of numbers; the theorems ending in _TO_NUM                    *)
(*   (TR_TENSOR_DIAGONAL_SEP_SCHEME_TO_NUM,                                  *)
(*   TR_TENSOR_DIAGONAL_NAME_SCHEME_TO_NUM,                                  *)
(*   TR_TENSOR_DIAGONAL_SUM_SCHEME_TO_NUM) transport a scheme over any       *)
(*   alphabet type to one over numbers (for the constructions of schemes).   *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_map.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Proof tools: transport of map notions along bijections of vertex sets     *)
(* (isomorphism invariance) and into finite sets of numbers.                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_EQUIV_NUM = prove
 (`!V:A->bool. FINITE V ==> ?W (e:A->num) e'. FINITE W /\ tr_tensor_diagonal_equiv V W e e'`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [FINITE_INDEX_NUMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num->bool` (X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:A->num`) THEN
  MAP_EVERY EXISTS_TAC [`k:num->bool`; `g:A->num`; `f:num->A`] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_equiv; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_DART = prove
 (`!(V:A->bool) (W:B->bool) e e'.
     tr_tensor_diagonal_equiv V W e e'
     ==> (!d. d IN tr_tensor_diagonal_dart V ==> tr_tensor_diagonal_on_dart e d IN tr_tensor_diagonal_dart W) /\
         (!d. d IN tr_tensor_diagonal_dart W
              ==> (e' (FST d),SND d) IN tr_tensor_diagonal_dart V /\
                  tr_tensor_diagonal_on_dart e (e' (FST d),SND d) = d)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_equiv; tr_tensor_diagonal_dart; tr_tensor_diagonal_on_dart;
    FORALL_PAIR_THM; IN_CROSS]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_MAP = prove
 (`!(V:A->bool) (W:B->bool) G H e e'.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d))
     ==> tr_tensor_diagonal_map W H`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_DART; tr_tensor_diagonal_map]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_SYM = prove
 (`!(V:A->bool) (W:B->bool) e e'. tr_tensor_diagonal_equiv V W e e' <=> tr_tensor_diagonal_equiv W V e' e`,
  REWRITE_TAC[tr_tensor_diagonal_equiv] THEN SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_SYM = prove
 (`!(V:A->bool) (W:B->bool) G H e e'.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d))
     ==> tr_tensor_diagonal_map W H /\ tr_tensor_diagonal_equiv W V e' e /\
         (!d. d IN tr_tensor_diagonal_dart W ==> G (tr_tensor_diagonal_on_dart e' d) = tr_tensor_diagonal_on_dart e' (H d))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_DART;
    tr_tensor_diagonal_map; tr_tensor_diagonal_equiv; tr_tensor_diagonal_on_dart]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PRECONN_IMP = prove
 (`!(V:A->bool) (W:B->bool) G H e e'.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d)) /\
     tr_tensor_diagonal_map_preconn V G
     ==> tr_tensor_diagonal_map_preconn W H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_preconn] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_equiv" with _ -> false)) THEN
  SUBGOAL_THEN `x = (e:A->B) ((e':B->A) x) /\ y = e (e' y)` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_MAP THEN
  MAP_EVERY EXISTS_TAC [`V:A->bool`; `G:A#num->A#num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_map_preconn]) THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`H:B#num->B#num`; `tr_tensor_diagonal_on_dart (e:A->B) d`] TR_TENSOR_DIAGONAL_MAP_REACH_FLIP) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PRECONN = prove
 (`!(V:A->bool) (W:B->bool) G H e e'.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d))
     ==> (tr_tensor_diagonal_map_preconn V G <=> tr_tensor_diagonal_map_preconn W H)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PRECONN_IMP;
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_SYM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_CARD = prove
 (`!(V:A->bool) (W:B->bool) e e'.
     FINITE V /\ tr_tensor_diagonal_equiv V W e e'
     ==> W = IMAGE e V /\ FINITE W /\ CARD W = CARD V`,
  ASM_SMT_TAC[tr_tensor_diagonal_equiv; IN_IMAGE; FINITE_IMAGE; CARD_IMAGE_INJ]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV = prove
 (`!(V:A->bool) (W:B->bool) G H e e' (L:A->C) (L':B->C) v.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d)) /\
     (!u. u IN V ==> L' (e u) = L u) /\ v IN V
     ==> tr_tensor_diagonal_map_env H L' (e v) = tr_tensor_diagonal_map_env G L v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "comm") (CONJUNCTS_THEN2 (LABEL_TAC "L") ASSUME_TAC)))) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_map_env; PAIR_EQ; RESTRICTION_EXTENSION; tr_tensor_diagonal_port;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_on_dart;
    TR_TENSOR_DIAGONAL_MAP_FLIP_IN]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR = prove
 (`!(V:A->bool) G (f:A->C) g v.
     tr_tensor_diagonal_map V G /\ v IN V /\ (!u. u IN V ==> f u = g u)
     ==> tr_tensor_diagonal_map_env G f v = tr_tensor_diagonal_map_env G g v`,
  ASM_SIMP_TAC[tr_tensor_diagonal_map_env; PAIR_EQ; RESTRICTION_EXTENSION; tr_tensor_diagonal_port;
    IN_ELIM_THM; tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_FLIP_IN]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV_COPY = prove
 (`!(V:A->bool) (W:B->bool) G e e' (L':B->C) v.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\ v IN V
     ==> tr_tensor_diagonal_map_env (tr_tensor_diagonal_map_rename G e e') L' (e v) =
         tr_tensor_diagonal_map_env G (\u. L' (e u)) v`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_RENAME_FLIP_APPLY]);;

(* A local test is the same for labellings that agree on the vertex set V.   *)
let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_CONGR_TAC V =
  REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN DISCH_TAC THEN
  REPEAT AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR THEN EXISTS_TAC V THEN ASM_SIMP_TAC[];;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FORALL = prove
 (`!(V:A->bool) (W:B->bool) e e' P.
     tr_tensor_diagonal_equiv V W e e'
     ==> ((!w. w IN W ==> P w) <=> (!v. v IN V ==> P (e v)))`,
  REWRITE_TAC[tr_tensor_diagonal_equiv] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_EXISTS_UNIQUE = prove
 (`!(V:A->bool) (W:B->bool) e e' P.
     tr_tensor_diagonal_equiv V W e e'
     ==> ((?!w. w IN W /\ P (e' w)) <=> (?!v. v IN V /\ P v))`,
  REWRITE_TAC[tr_tensor_diagonal_equiv; EXISTS_UNIQUE] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_INJ = prove
 (`!(V:A->bool) (W:B->bool) e e'.
     tr_tensor_diagonal_equiv V W e e' ==> !x y. x IN V /\ y IN V /\ e x = e y ==> x = y`,
  ASM_SMT_TAC[tr_tensor_diagonal_equiv]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_NSUM = prove
 (`!(V:A->bool) (W:B->bool) e e' f.
     FINITE V /\ tr_tensor_diagonal_equiv V W e e'
     ==> nsum W f = nsum V (\v. f (e v))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_CARD; NSUM_IMAGE;
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_INJ; o_DEF]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_PRECONN_CONGR = prove
 (`!(V:A->bool) G H.
     tr_tensor_diagonal_map V G /\ (!d. d IN tr_tensor_diagonal_dart V ==> H d = G d)
     ==> (tr_tensor_diagonal_map_preconn V G <=> tr_tensor_diagonal_map_preconn V H)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PRECONN THEN
  MAP_EVERY EXISTS_TAC [`\x:A. x`; `\x:A. x`] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_equiv; tr_tensor_diagonal_on_dart]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_PART_RELABEL = prove
 (`!(V:A->bool) G (p:A->I) (f:I->J).
     tr_tensor_diagonal_map V G /\
     (!x y. x IN IMAGE p V /\ y IN IMAGE p V /\ f x = f y ==> x = y) /\
     tr_tensor_diagonal_map_part V G p
     ==> tr_tensor_diagonal_map_part V G (\v. f (p v))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "part"))) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_part] THEN X_GEN_TAC `j:J` THEN
  ASM_CASES_TAC `?v0:A. v0 IN V /\ (f:I->J) ((p:A->I) v0) = j` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!v:A. v IN V ==> ((f:I->J) ((p:A->I) v) = j <=> p v = p v0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `{v:A | v IN V /\ (f:I->J) ((p:A->I) v) = j} = {v | v IN V /\ p v = p v0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "part" (MP_TAC o SPEC `(p:A->I) v0` o REWRITE_RULE[tr_tensor_diagonal_map_part]) THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_PRECONN_CONGR THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_INDUCE];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_induce;
        TR_TENSOR_DIAGONAL_MAP_FLIP_IN]];
    ASM_SMT_TAC[tr_tensor_diagonal_map_preconn]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PART = prove
 (`!(V:A->bool) (W:B->bool) G H e e' (p:A->K) (q:B->K).
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d)) /\
     (!v. v IN V ==> q (e v) = p v)
     ==> (tr_tensor_diagonal_map_part W H q <=> tr_tensor_diagonal_map_part V G p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "map") (CONJUNCTS_THEN2 (LABEL_TAC "eq")
    (CONJUNCTS_THEN2 (LABEL_TAC "comm") (LABEL_TAC "pq")))) THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv]) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_part] THEN AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPECL [`{v | v IN V /\ (p:A->K) v = i}`; `{w | w IN W /\ (q:B->K) w = i}`;
                 `tr_tensor_diagonal_map_induce (G:A#num->A#num) (\v. (p:A->K) v = i)`;
                 `tr_tensor_diagonal_map_induce (H:B#num->B#num) (\w. (q:B->K) w = i)`;
                 `e:A->B`; `e':B->A`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PRECONN) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o SYM)] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_INDUCE];
    ASM_SMT_TAC[tr_tensor_diagonal_equiv];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_induce;
      tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_FLIP_IN]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART = prove
 (`!V:A->bool. FINITE V ==> FINITE (tr_tensor_diagonal_dart V)`,
  SIMP_TAC[tr_tensor_diagonal_dart; FINITE_CROSS; tr_tensor_diagonal_port; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY = prove
 (`!(V:A->bool) G.
     FINITE V /\ tr_tensor_diagonal_map V G
     ==> ?W (e:A->num) e'.
           FINITE W /\ tr_tensor_diagonal_equiv V W e e' /\ W = IMAGE e V /\ CARD W = CARD V /\
           tr_tensor_diagonal_map W (tr_tensor_diagonal_map_rename G e e') /\
           (!d. d IN tr_tensor_diagonal_dart V
                ==> tr_tensor_diagonal_map_rename G e e' (tr_tensor_diagonal_on_dart e d) =
                    tr_tensor_diagonal_on_dart e (G d)) /\
           (tr_tensor_diagonal_map_preconn V G <=>
            tr_tensor_diagonal_map_preconn W (tr_tensor_diagonal_map_rename G e e'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `W:num->bool` (X_CHOOSE_THEN `e:A->num` (X_CHOOSE_THEN `e':num->A`
    STRIP_ASSUME_TAC)) o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_EQUIV_NUM) THEN
  MAP_EVERY EXISTS_TAC [`W:num->bool`; `e:A->num`; `e':num->A`] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_on_dart;
    TR_TENSOR_DIAGONAL_MAP_RENAME_FLIP_APPLY; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_CARD;
    TR_TENSOR_DIAGONAL_MAP_RENAME; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PRECONN]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_equiv" with _ -> false));;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY_TAC =
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->bool` (X_CHOOSE_THEN `e:A->num` (X_CHOOSE_THEN `e':num->A`
    STRIP_ASSUME_TAC)));;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FORALL_W_TAC =
  MP_TAC(ISPECL [`V:A->bool`; `W:num->bool`; `e:A->num`; `e':num->A`]
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FORALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_W_TAC lab =
  TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FORALL_W_TAC THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e':num->A) ((e:A->num) v) = v` SUBST1_TAC THENL
   [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [lab,`L:A->B`]
     `tr_tensor_diagonal_map_env (tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e')
        (\w. (L:A->B) ((e':num->A) w)) (e v) =
      tr_tensor_diagonal_map_env G L v`) SUBST1_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `W:num->bool`; `e':num->A`] THEN ASM_REWRITE_TAC[] THEN
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]];;


(* ------------------------------------------------------------------------- *)
(* Arcs, sparse maps, crossing darts.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_map_arcs = new_definition
 `tr_tensor_diagonal_map_arcs (V:A->bool) (G:A#num->A#num) (p:A->I) (s:I->bool) =
    {z:I#I | FST z IN s /\ SND z IN s /\ ~(FST z = SND z) /\
             ?d. d IN tr_tensor_diagonal_dart V /\ p (FST d) = FST z /\ p (FST (G d)) = SND z}`;;

let TR_TENSOR_DIAGONAL_MAP_MEM_ARCS = prove
 (`!(V:A->bool) (G:A#num->A#num) (p:A->I) s z.
     z IN tr_tensor_diagonal_map_arcs V G p s <=>
     FST z IN s /\ SND z IN s /\ ~(FST z = SND z) /\
     ?d. d IN tr_tensor_diagonal_dart V /\ p (FST d) = FST z /\ p (FST (G d)) = SND z`,
    REWRITE_TAC[tr_tensor_diagonal_map_arcs; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ARCS = prove
 (`!(V:A->bool) (W:B->bool) G H e e' (p:A->I) (q:B->I) s.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d)) /\
     (!v. v IN V ==> q (e v) = p v)
     ==> tr_tensor_diagonal_map_arcs W H q s = tr_tensor_diagonal_map_arcs V G p s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "map") (CONJUNCTS_THEN2 (LABEL_TAC "eq")
    (CONJUNCTS_THEN2 (LABEL_TAC "comm") (LABEL_TAC "pq")))) THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_DART) THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv]) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_arcs; EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    TR_TENSOR_DIAGONAL_MAP_FLIP_IN]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ARCS_RELABEL = prove
 (`!(V:A->bool) G (p:A->I) (f:I->J) s.
     tr_tensor_diagonal_map V G /\
     (!x y. x IN IMAGE p V UNION s /\ y IN IMAGE p V UNION s /\ f x = f y ==> x = y)
     ==> tr_tensor_diagonal_map_arcs V G (\v. f (p v)) (IMAGE f s) =
         IMAGE (\z. f (FST z),f (SND z)) (tr_tensor_diagonal_map_arcs V G p s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; tr_tensor_diagonal_map_arcs; IN_ELIM_THM] THEN
  X_GEN_TAC `z:J#J` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:I` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:I` STRIP_ASSUME_TAC)
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:A#num` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `(a:I,b:I)` THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART;
      TR_TENSOR_DIAGONAL_MAP_FLIP_IN; IN_IMAGE];
    ASM_SMT_TAC[]]);;


let tr_tensor_diagonal_map_sparse = new_definition
 `tr_tensor_diagonal_map_sparse (V:A->bool) (G:A#num->A#num) k <=>
    !(p:A->num) s.
      tr_tensor_diagonal_map_part V G p /\ FINITE s
      ==> CARD (tr_tensor_diagonal_map_arcs V G p s) <= 200 * (CARD s + k)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_SPARSE = prove
 (`!(V:A->bool) (W:B->bool) G H e e' k.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d))
     ==> (tr_tensor_diagonal_map_sparse W H k <=> tr_tensor_diagonal_map_sparse V G k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv] o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_sparse] THEN EQ_TAC THEN DISCH_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`\w:B. (p:A->num) ((e':B->A) w)`; `s:num->bool`]) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PART;
      TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ARCS];
    MAP_EVERY X_GEN_TAC [`q:B->num`; `s:num->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`\v:A. (q:B->num) ((e:A->B) v)`; `s:num->bool`]) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PART;
      TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ARCS]]);;


let TR_TENSOR_DIAGONAL_MAP_SPARSE_ANY = prove
 (`!(V:A->bool) (G:A#num->A#num) k (p:A->I) s.
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_sparse V G k /\
     tr_tensor_diagonal_map_part V G p /\ FINITE s
     ==> CARD (tr_tensor_diagonal_map_arcs V G p s) <= 200 * (CARD s + k)`,
    REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (IMAGE (p:A->I) V UNION s)` MP_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_EQUIV_NUM) THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->bool` (X_CHOOSE_THEN `f:I->num` (X_CHOOSE_THEN `f':num->I`
    STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_INJ) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`\v:A. (f:I->num) ((p:A->I) v)`; `IMAGE (f:I->num) s`] o
    REWRITE_RULE[tr_tensor_diagonal_map_sparse]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_PART_RELABEL THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `p:A->I`; `f:I->num`; `s:I->bool`]
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ARCS_RELABEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `CARD (IMAGE (f:I->num) s) = CARD (s:I->bool)` SUBST1_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ]; ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `a = b ==> b <= c ==> a <= c`) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_arcs; IN_ELIM_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(s:I->bool) CROSS s` THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; tr_tensor_diagonal_map_arcs; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[]]);;

let tr_tensor_diagonal_map_cross = new_definition
 `tr_tensor_diagonal_map_cross (V:A->bool) (G:A#num->A#num) (p:A->I) =
    CARD {d | d IN tr_tensor_diagonal_dart V /\ ~(p (FST d) = p (FST (G d)))}`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_CROSS = prove
 (`!(V:A->bool) (W:B->bool) G H e e' (p:A->I) (q:B->I).
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d)) /\
     (!v. v IN V ==> q (e v) = p v)
     ==> tr_tensor_diagonal_map_cross W H q = tr_tensor_diagonal_map_cross V G p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "map") (CONJUNCTS_THEN2 (LABEL_TAC "eq")
    (CONJUNCTS_THEN2 (LABEL_TAC "comm") (LABEL_TAC "pq"))))) THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_DART) THEN
  USE_THEN "eq" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv]) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_cross] THEN
  MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
  MAP_EVERY EXISTS_TAC [`\d:B#num. ((e':B->A) (FST d),SND d)`; `tr_tensor_diagonal_on_dart
    (e:A->B)`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; tr_tensor_diagonal_dart; FINITE_CROSS; tr_tensor_diagonal_port;
      FINITE_NUMSEG_LT];
    ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART;
      TR_TENSOR_DIAGONAL_MAP_FLIP_IN]]);;


let TR_TENSOR_DIAGONAL_MAP_CARD_RANGE_LE_CROSS_ADD_ONE = prove
 (`!(V:A->bool) (G:A#num->A#num) (p:A->I).
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_preconn V G
     ==> CARD (IMAGE p V) <= tr_tensor_diagonal_map_cross V G p + 1`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `V:A->bool = {}` THENL
   [ASM_REWRITE_TAC[IMAGE_CLAUSES; CARD_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x:A` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC `D = {d | d IN tr_tensor_diagonal_dart V /\ ~((p:A->I) (FST d) = p (FST ((G:A#num->A#num) d)))}` THEN
  SUBGOAL_THEN `FINITE (D:A#num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (p:A->I) V SUBSET (p x) INSERT IMAGE (\d. p (FST ((G:A#num->A#num) d))) D` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A#num->A#num`; `x:A`; `y:A`;
      `\z:A. z IN V /\ (p:A->I) z IN (p x) INSERT IMAGE (\d. p (FST ((G:A#num->A#num) d))) D`]
      TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_map_preconn]) THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_INSERT];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_MAP_FLIP_IN) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(p:A->I) (FST ((G:A#num->A#num) (v,i))) = p v` THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN DISJ2_TAC THEN EXISTS_TAC `(v:A,i:num)` THEN
        REWRITE_TAC[] THEN EXPAND_TAC "D" THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_SUBSET; FINITE_INSERT; FINITE_IMAGE; CARD_CLAUSES;
    tr_tensor_diagonal_map_cross; CARD_IMAGE_LE]);;

(* ------------------------------------------------------------------------- *)
(* The separator specification.                                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_cut = new_definition
 `tr_tensor_diagonal_cut (V:A->bool) (G:A#num->A#num) (name:A->I) (key:A->I) a K <=>
    tr_tensor_diagonal_map_part V G key /\
    (!v. v IN V ==> ?w. w IN V /\ key w = key v /\ name w = key v) /\
    (!i. CARD {v | v IN V /\ key v = i} <= K) /\
    (!k. tr_tensor_diagonal_map_sparse V G k
         ==> a * tr_tensor_diagonal_map_cross V G key <= CARD V + K * k)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_CUT = prove
 (`!(V:A->bool) (W:B->bool) G H e e' (name:A->I) (key:A->I) (name':B->I) (key':B->I) a K.
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     (!d. d IN tr_tensor_diagonal_dart V ==> H (tr_tensor_diagonal_on_dart e d) = tr_tensor_diagonal_on_dart e (G d)) /\
     (!v. v IN V ==> name' (e v) = name v /\ key' (e v) = key v)
     ==> (tr_tensor_diagonal_cut W H name' key' a K <=> tr_tensor_diagonal_cut V G name key a K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `W:B->bool`; `G:A#num->A#num`; `H:B#num->B#num`; `e:A->B`; `e':B->A`;
                 `key:A->I`; `key':B->I`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_PART) THEN
  MP_TAC(ISPECL [`V:A->bool`; `W:B->bool`; `G:A#num->A#num`; `H:B#num->B#num`; `e:A->B`; `e':B->A`;
                 `key:A->I`; `key':B->I`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_CROSS) THEN
  MP_TAC(ISPECL [`V:A->bool`; `W:B->bool`; `G:A#num->A#num`; `H:B#num->B#num`; `e:A->B`; `e':B->A`]
                TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_SPARSE) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_CARD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)))) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_cut] THEN
  MATCH_MP_TAC(TAUT `(b <=> b') /\ (c <=> c') ==> (a /\ b /\ c /\ d <=> a /\ b' /\ c' /\ d)`) THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN MAP_EVERY EXISTS_TAC [`e':B->A`; `e:A->B`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_equiv]) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; IN_IMAGE] THEN ASM_SMT_TAC[]);;


(* Unique labellings (existential uniqueness of a labelling of V with        *)
(* values in X).                                                             *)

let tr_tensor_diagonal_unique_labelling = new_definition
 `tr_tensor_diagonal_unique_labelling (V:A->bool) (X:B->bool) (P:(A->B)->bool) <=>
    ?c. (!v. v IN V ==> c v IN X) /\ P c /\
        !c'. (!v. v IN V ==> c' v IN X) /\ P c' ==> !v. v IN V ==> c' v = c v`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_UNIQUE = prove
 (`!(V:A->bool) (W:B->bool) e e' (X:C->bool) P Q.
     tr_tensor_diagonal_equiv V W e e' /\
     (!c'. Q c' <=> P (\v. c' (e v))) /\
     (!c c'. (!v. v IN V ==> c v = c' v) ==> (P c <=> P c')) /\
     tr_tensor_diagonal_unique_labelling W X Q
     ==> tr_tensor_diagonal_unique_labelling V X P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_unique_labelling; tr_tensor_diagonal_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "QP")
    (CONJUNCTS_THEN2 (LABEL_TAC "cong") (X_CHOOSE_THEN `c:B->C` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `\v:A. (c:B->C) ((e:A->B) v)` THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    USE_THEN "QP" (fun th -> ASM_SMT_TAC[]);
    X_GEN_TAC `c1:A->C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\w:B. (c1:A->C) ((e':B->A) w)`) THEN
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ALPHA_UNIQUE = prove
 (`!(V:A->bool) (X:B->bool) (W:C->bool) f f' P P'.
     tr_tensor_diagonal_equiv X W f f' /\
     (!c'. P' c' <=> P (\v. f' (c' v))) /\
     (!c c'. (!v. v IN V ==> c v = c' v) ==> (P c <=> P c')) /\
     tr_tensor_diagonal_unique_labelling V X P
     ==> tr_tensor_diagonal_unique_labelling V W P'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_unique_labelling; tr_tensor_diagonal_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "fX") (LABEL_TAC "fW")) (CONJUNCTS_THEN2 (LABEL_TAC "PP")
    (CONJUNCTS_THEN2 (LABEL_TAC "cong") (X_CHOOSE_THEN `c:A->B` (CONJUNCTS_THEN2 (LABEL_TAC "cX")
      (CONJUNCTS_THEN2 (LABEL_TAC "Pc") (LABEL_TAC "uniq"))))))) THEN
  EXISTS_TAC `\v:A. (f:B->C) ((c:A->B) v)` THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_UL_EXISTS_TAC =
  FIRST_ASSUM(fun th -> let c = concl th in
    if (try fst(dest_const(fst(strip_comb c))) = "tr_tensor_diagonal_unique_labelling" with _ -> false)
    then EXISTS_TAC (rand c) else NO_TAC);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ALPHA_COPY_TAC tm =
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_EQUIV_NUM o
    check (fun th -> try rand(concl th) = tm && fst(dest_const(rator(concl th))) = "FINITE" with _ -> false)) THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->bool` (X_CHOOSE_THEN `f:B->num` (X_CHOOSE_THEN `f':num->B`
    STRIP_ASSUME_TAC)));;


let tr_tensor_diagonal_sep_scheme_INDUCT,tr_tensor_diagonal_sep_scheme_RECURSION = define_type
 "tr_tensor_diagonal_sep_scheme =
    tr_tensor_diagonal_mk_sep_scheme (A->bool) ((num#A)#(num->(num#A)#num)->bool) (A->num)";;

let tr_tensor_diagonal_sep_scheme_alphabet = define
 `tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_mk_sep_scheme (X:B->bool) ts ky) = X`;;

let tr_tensor_diagonal_sep_scheme_test = define
 `tr_tensor_diagonal_sep_scheme_test (tr_tensor_diagonal_mk_sep_scheme (X:B->bool) ts ky) = ts`;;

let tr_tensor_diagonal_sep_scheme_key = define
 `tr_tensor_diagonal_sep_scheme_key (tr_tensor_diagonal_mk_sep_scheme (X:B->bool) ts ky) = ky`;;

let tr_tensor_diagonal_sep_scheme = new_definition
 `tr_tensor_diagonal_sep_scheme M a K (S:(B)tr_tensor_diagonal_sep_scheme) <=>
    FINITE (tr_tensor_diagonal_sep_scheme_alphabet S) /\
    (!x. x IN tr_tensor_diagonal_sep_scheme_alphabet S ==> tr_tensor_diagonal_sep_scheme_key S x < M) /\
    (!(V:num->bool) G (n:num->num).
       FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> n v < M) /\
       (!v w. v IN V /\ w IN V /\ n v = n w ==> v = w)
       ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_sep_scheme_alphabet S)
             (\c. !v. v IN V
                      ==> tr_tensor_diagonal_sep_scheme_test S
                            (tr_tensor_diagonal_map_env G (\v. n v,c v) v))) /\
    (!(V:num->bool) G (n:num->num) c.
       FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> n v < M) /\
       (!v w. v IN V /\ w IN V /\ n v = n w ==> v = w) /\
       (!v. v IN V ==> c v IN tr_tensor_diagonal_sep_scheme_alphabet S) /\
       (!v. v IN V ==> tr_tensor_diagonal_sep_scheme_test S (tr_tensor_diagonal_map_env G (\v. n v,c v) v))
       ==> tr_tensor_diagonal_cut V G n (\v. tr_tensor_diagonal_sep_scheme_key S (c v)) a K)`;;

let TR_TENSOR_DIAGONAL_SEP_SCHEME_VALID_ANY = prove
 (`!M a K (S:(B)tr_tensor_diagonal_sep_scheme) (V:A->bool) G (n:A->num).
     tr_tensor_diagonal_sep_scheme M a K S /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> n v < M) /\
     (!v w. v IN V /\ w IN V /\ n v = n w ==> v = w)
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_sep_scheme_alphabet S)
           (\c. !v. v IN V
                    ==> tr_tensor_diagonal_sep_scheme_test S (tr_tensor_diagonal_map_env G (\v. n v,c v) v))`,
    REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->bool` (X_CHOOSE_THEN `e:A->num` (X_CHOOSE_THEN `e':num->A`
    STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_sep_scheme]) THEN
  DISCH_THEN(MP_TAC o SPECL [`W:num->bool`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
                             `\w:num. (n:A->num) ((e':num->A) w)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_equiv]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:B`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_UNIQUE) THEN
  MAP_EVERY EXISTS_TAC [`W:num->bool`; `e:A->num`; `e':num->A`] THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_UL_EXISTS_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV; tr_tensor_diagonal_equiv];
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_CONGR_TAC `V:A->bool`]);;

let TR_TENSOR_DIAGONAL_SEP_SCHEME_CUT_ANY = prove
 (`!M a K (S:(B)tr_tensor_diagonal_sep_scheme) (V:A->bool) G (n:A->num) c.
     tr_tensor_diagonal_sep_scheme M a K S /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> n v < M) /\
     (!v w. v IN V /\ w IN V /\ n v = n w ==> v = w) /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_sep_scheme_alphabet S) /\
     (!v. v IN V ==> tr_tensor_diagonal_sep_scheme_test S (tr_tensor_diagonal_map_env G (\v. n v,c v) v))
     ==> tr_tensor_diagonal_cut V G n (\v. tr_tensor_diagonal_sep_scheme_key S (c v)) a K`,
    REPEAT STRIP_TAC THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_sep_scheme]) THEN
  DISCH_THEN(MP_TAC o SPECL [`W:num->bool`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
                             `\w:num. (n:A->num) ((e':num->A) w)`; `\w:num. (c:A->B) ((e':num->A) w)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_CUT THEN
  MAP_EVERY EXISTS_TAC [`e:A->num`; `e':num->A`] THEN ASM_REWRITE_TAC[] THEN
  TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_SEP_SCHEME_TO_NUM = prove
 (`!M a K (S:(B)tr_tensor_diagonal_sep_scheme).
     tr_tensor_diagonal_sep_scheme M a K S
     ==> ?S':(num)tr_tensor_diagonal_sep_scheme.
           tr_tensor_diagonal_sep_scheme M a K S' /\
           CARD (tr_tensor_diagonal_sep_scheme_alphabet S') = CARD (tr_tensor_diagonal_sep_scheme_alphabet S)`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th -> LABEL_TAC "S" th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[tr_tensor_diagonal_sep_scheme] th)) THEN
  TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ALPHA_COPY_TAC `tr_tensor_diagonal_sep_scheme_alphabet (S:(B)tr_tensor_diagonal_sep_scheme)` THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_sep_scheme (W:num->bool)
                (\en. tr_tensor_diagonal_sep_scheme_test (S:(B)tr_tensor_diagonal_sep_scheme)
                        (tr_tensor_diagonal_env_map (\x:num#num. FST x,(f':num->B) (SND x)) en))
                (\y. tr_tensor_diagonal_sep_scheme_key S (f' y))` THEN
  REWRITE_TAC[tr_tensor_diagonal_sep_scheme; tr_tensor_diagonal_sep_scheme_alphabet;
              tr_tensor_diagonal_sep_scheme_test; tr_tensor_diagonal_sep_scheme_key; TR_TENSOR_DIAGONAL_MAP_ENV_MAP] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_sep_scheme_alphabet (S:(B)tr_tensor_diagonal_sep_scheme)`; `W:num->bool`;
                 `f:B->num`; `f':num->B`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_equiv" with _ -> false)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ALPHA_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_sep_scheme_alphabet (S:(B)tr_tensor_diagonal_sep_scheme)`;
                          `f:B->num`; `f':num->B`;
                          `\c. !v. v IN V ==> tr_tensor_diagonal_sep_scheme_test (S:(B)tr_tensor_diagonal_sep_scheme)
                                 (tr_tensor_diagonal_map_env G (\v. (n:num->num) v,(c:num->B) v) v)`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_CONGR_TAC `V:num->bool`;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`V:num->bool`; `G:num#num->num#num`; `n:num->num`;
                                  `\v:num. (f':num->B) ((c:num->num) v)`]) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Related local certificates: names and sums.                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_name_scheme_INDUCT,tr_tensor_diagonal_name_scheme_RECURSION = define_type
 "tr_tensor_diagonal_name_scheme =
    tr_tensor_diagonal_mk_name_scheme (A->bool) (A#(num->A#num)->bool->bool) (A->num)";;

let tr_tensor_diagonal_name_scheme_alphabet = define
 `tr_tensor_diagonal_name_scheme_alphabet (tr_tensor_diagonal_mk_name_scheme (X:B->bool) ts nm) = X`;;

let tr_tensor_diagonal_name_scheme_test = define
 `tr_tensor_diagonal_name_scheme_test (tr_tensor_diagonal_mk_name_scheme (X:B->bool) ts nm) = ts`;;

let tr_tensor_diagonal_name_scheme_name = define
 `tr_tensor_diagonal_name_scheme_name (tr_tensor_diagonal_mk_name_scheme (X:B->bool) ts nm) = nm`;;

let tr_tensor_diagonal_name_scheme = new_definition
 `tr_tensor_diagonal_name_scheme M (N:(B)tr_tensor_diagonal_name_scheme) <=>
    FINITE (tr_tensor_diagonal_name_scheme_alphabet N) /\
    CARD (tr_tensor_diagonal_name_scheme_alphabet N) <= (M + 2) EXP 10 /\
    (!x. x IN tr_tensor_diagonal_name_scheme_alphabet N ==> tr_tensor_diagonal_name_scheme_name N x < M) /\
    (!(V:num->bool) G root.
       FINITE V /\ tr_tensor_diagonal_map V G /\ CARD V <= M /\ (?!v. v IN V /\ root v) /\
       tr_tensor_diagonal_map_preconn V G
       ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_name_scheme_alphabet N)
             (\c. !v. v IN V ==> tr_tensor_diagonal_name_scheme_test N (tr_tensor_diagonal_map_env G c v) (root v))) /\
    (!(V:num->bool) G root c.
       FINITE V /\ tr_tensor_diagonal_map V G /\ (?!v. v IN V /\ root v) /\
       (!v. v IN V ==> c v IN tr_tensor_diagonal_name_scheme_alphabet N) /\
       (!v. v IN V ==> tr_tensor_diagonal_name_scheme_test N (tr_tensor_diagonal_map_env G c v) (root v))
       ==> tr_tensor_diagonal_map_preconn V G /\
           (!v w. v IN V /\ w IN V /\
                  tr_tensor_diagonal_name_scheme_name N (c v) = tr_tensor_diagonal_name_scheme_name N (c w)
                  ==> v = w) /\
           CARD V <= M) /\
    (!(V:num->bool) G root c v.
       FINITE V /\ tr_tensor_diagonal_map V G /\
       (!v. v IN V ==> c v IN tr_tensor_diagonal_name_scheme_alphabet N) /\
       (!v. v IN V ==> tr_tensor_diagonal_name_scheme_test N (tr_tensor_diagonal_map_env G c v) (root v)) /\
       v IN V
       ==> ?w. w IN V /\ root w)`;;

let TR_TENSOR_DIAGONAL_NAME_SCHEME_VALID_ANY = prove
 (`!M (N:(B)tr_tensor_diagonal_name_scheme) (V:A->bool) G root.
     tr_tensor_diagonal_name_scheme M N /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ CARD V <= M /\ (?!v. v IN V /\ root v) /\
     tr_tensor_diagonal_map_preconn V G
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_name_scheme_alphabet N)
           (\c. !v. v IN V ==> tr_tensor_diagonal_name_scheme_test N (tr_tensor_diagonal_map_env G c v) (root v))`,
    MAP_EVERY X_GEN_TAC [`M:num`; `N:(B)tr_tensor_diagonal_name_scheme`; `V:A->bool`; `G:A#num->A#num`; `rt:A->bool`] THEN
  STRIP_TAC THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_name_scheme]) THEN
  DISCH_THEN(MP_TAC o SPECL [`W:num->bool`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
                             `\w:num. (rt:A->bool) ((e':num->A) w)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_EXISTS_UNIQUE]; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:B`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_UNIQUE) THEN
  MAP_EVERY EXISTS_TAC [`W:num->bool`; `e:A->num`; `e':num->A`] THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_UL_EXISTS_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `c':num->B` THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FORALL_W_TAC THEN
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV_COPY];
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_CONGR_TAC `V:A->bool`]);;

let TR_TENSOR_DIAGONAL_NAME_SCHEME_SOUND_ANY = prove
 (`!M (N:(B)tr_tensor_diagonal_name_scheme) (V:A->bool) G root c.
     tr_tensor_diagonal_name_scheme M N /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ (?!v. v IN V /\ root v) /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_name_scheme_alphabet N) /\
     (!v. v IN V ==> tr_tensor_diagonal_name_scheme_test N (tr_tensor_diagonal_map_env G c v) (root v))
     ==> tr_tensor_diagonal_map_preconn V G /\
         (!v w. v IN V /\ w IN V /\
                tr_tensor_diagonal_name_scheme_name N (c v) = tr_tensor_diagonal_name_scheme_name N (c w)
                ==> v = w) /\
         CARD V <= M`,
    MAP_EVERY X_GEN_TAC [`M:num`; `N:(B)tr_tensor_diagonal_name_scheme`; `V:A->bool`; `G:A#num->A#num`;
                       `rt:A->bool`; `c:A->B`] THEN
  STRIP_TAC THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[tr_tensor_diagonal_name_scheme]) THEN
  DISCH_THEN(MP_TAC o SPECL [`W:num->bool`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
                             `\w:num. (rt:A->bool) ((e':num->A) w)`; `\w:num. (c:A->B) ((e':num->A) w)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:A->bool`; `W:num->bool`; `e:A->num`; `e':num->A`; `rt:A->bool`]
      TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_EXISTS_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[]; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_W_TAC `c:A->B`];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_INJ) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_NAME_SCHEME_ROOTED_ANY = prove
 (`!M (N:(B)tr_tensor_diagonal_name_scheme) (V:A->bool) G root c v.
     tr_tensor_diagonal_name_scheme M N /\
     FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_name_scheme_alphabet N) /\
     (!v. v IN V ==> tr_tensor_diagonal_name_scheme_test N (tr_tensor_diagonal_map_env G c v) (root v)) /\
     v IN V
     ==> ?w. w IN V /\ root w`,
    MAP_EVERY X_GEN_TAC [`M:num`; `N:(B)tr_tensor_diagonal_name_scheme`; `V:A->bool`; `G:A#num->A#num`;
                       `rt:A->bool`; `c:A->B`; `v0:A`] THEN
  STRIP_TAC THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[tr_tensor_diagonal_name_scheme]) THEN
  DISCH_THEN(MP_TAC o SPECL [`W:num->bool`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
                             `\w:num. (rt:A->bool) ((e':num->A) w)`; `\w:num. (c:A->B) ((e':num->A) w)`;
                             `(e:A->num) v0`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[]; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_W_TAC `c:A->B`; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[]];
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_NAME_SCHEME_TO_NUM = prove
 (`!M (N:(B)tr_tensor_diagonal_name_scheme).
     tr_tensor_diagonal_name_scheme M N
     ==> ?N':(num)tr_tensor_diagonal_name_scheme.
           tr_tensor_diagonal_name_scheme M N' /\
           CARD (tr_tensor_diagonal_name_scheme_alphabet N') = CARD (tr_tensor_diagonal_name_scheme_alphabet N)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_name_scheme] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nm")
    (CONJUNCTS_THEN2 (LABEL_TAC "valid") (CONJUNCTS_THEN2 (LABEL_TAC "sound") (LABEL_TAC "rooted")))))) THEN
  TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ALPHA_COPY_TAC `tr_tensor_diagonal_name_scheme_alphabet (N:(B)tr_tensor_diagonal_name_scheme)` THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_name_scheme (W:num->bool)
                (\en r. tr_tensor_diagonal_name_scheme_test (N:(B)tr_tensor_diagonal_name_scheme)
                          (tr_tensor_diagonal_env_map (f':num->B) en) r)
                (\y. tr_tensor_diagonal_name_scheme_name N (f' y))` THEN
  REWRITE_TAC[tr_tensor_diagonal_name_scheme_alphabet; tr_tensor_diagonal_name_scheme_test;
              tr_tensor_diagonal_name_scheme_name; TR_TENSOR_DIAGONAL_MAP_ENV_MAP] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_name_scheme_alphabet (N:(B)tr_tensor_diagonal_name_scheme)`; `W:num->bool`;
                 `f:B->num`; `f':num->B`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_equiv" with _ -> false)) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "nm" (fun nm -> ASM_SMT_TAC[]);
    MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ALPHA_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_name_scheme_alphabet (N:(B)tr_tensor_diagonal_name_scheme)`;
                          `f:B->num`; `f':num->B`;
                          `\c. !v. v IN V ==> tr_tensor_diagonal_name_scheme_test (N:(B)tr_tensor_diagonal_name_scheme)
                                 (tr_tensor_diagonal_map_env G (c:num->B) v) ((rt:num->bool) v)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      BETA_TAC THEN REWRITE_TAC[];
      TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_CONGR_TAC `V:num->bool`;
      USE_THEN "valid" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `c:num->num`; `v0:num`] THEN
    STRIP_TAC THEN
    USE_THEN "rooted" (MP_TAC o SPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`;
                                       `\v:num. (f':num->B) ((c:num->num) v)`; `v0:num`]) THEN
    ASM_SMT_TAC[]]);;

let tr_tensor_diagonal_sum_scheme_INDUCT,tr_tensor_diagonal_sum_scheme_RECURSION = define_type
 "tr_tensor_diagonal_sum_scheme =
    tr_tensor_diagonal_mk_sum_scheme (A->bool) (A#(num->A#num)->bool->num->bool) (A->num)";;

let tr_tensor_diagonal_sum_scheme_alphabet = define
 `tr_tensor_diagonal_sum_scheme_alphabet (tr_tensor_diagonal_mk_sum_scheme (X:B->bool) ts tt) = X`;;

let tr_tensor_diagonal_sum_scheme_test = define
 `tr_tensor_diagonal_sum_scheme_test (tr_tensor_diagonal_mk_sum_scheme (X:B->bool) ts tt) = ts`;;

let tr_tensor_diagonal_sum_scheme_total = define
 `tr_tensor_diagonal_sum_scheme_total (tr_tensor_diagonal_mk_sum_scheme (X:B->bool) ts tt) = tt`;;

let tr_tensor_diagonal_sum_scheme = new_definition
 `tr_tensor_diagonal_sum_scheme M B (S:(C)tr_tensor_diagonal_sum_scheme) <=>
    FINITE (tr_tensor_diagonal_sum_scheme_alphabet S) /\
    CARD (tr_tensor_diagonal_sum_scheme_alphabet S) <= (M + B + 2) EXP 10 /\
    (!(V:num->bool) G root (wt:num->num).
       FINITE V /\ tr_tensor_diagonal_map V G /\ CARD V <= M /\ (?!v. v IN V /\ root v) /\
       tr_tensor_diagonal_map_preconn V G /\ (!v. v IN V ==> wt v <= B)
       ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_sum_scheme_alphabet S)
             (\c. !v. v IN V
                      ==> tr_tensor_diagonal_sum_scheme_test S (tr_tensor_diagonal_map_env G c v) (root v) (wt v))) /\
    (!(V:num->bool) G root (wt:num->num) c v.
       FINITE V /\ tr_tensor_diagonal_map V G /\ (?!v. v IN V /\ root v) /\
       (!v. v IN V ==> c v IN tr_tensor_diagonal_sum_scheme_alphabet S) /\
       (!v. v IN V ==> tr_tensor_diagonal_sum_scheme_test S (tr_tensor_diagonal_map_env G c v) (root v) (wt v)) /\
       v IN V
       ==> tr_tensor_diagonal_sum_scheme_total S (c v) = nsum V wt)`;;

let TR_TENSOR_DIAGONAL_SUM_SCHEME_VALID_ANY = prove
 (`!M B (S:(C)tr_tensor_diagonal_sum_scheme) (V:A->bool) G root (wt:A->num).
     tr_tensor_diagonal_sum_scheme M B S /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ CARD V <= M /\ (?!v. v IN V /\ root v) /\
     tr_tensor_diagonal_map_preconn V G /\ (!v. v IN V ==> wt v <= B)
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_sum_scheme_alphabet S)
           (\c. !v. v IN V
                    ==> tr_tensor_diagonal_sum_scheme_test S (tr_tensor_diagonal_map_env G c v) (root v) (wt v))`,
    MAP_EVERY X_GEN_TAC [`M:num`; `B:num`; `S:(C)tr_tensor_diagonal_sum_scheme`; `V:A->bool`; `G:A#num->A#num`;
                       `rt:A->bool`; `wt:A->num`] THEN
  STRIP_TAC THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_sum_scheme]) THEN
  DISCH_THEN(MP_TAC o SPECL [`W:num->bool`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
                             `\w:num. (rt:A->bool) ((e':num->A) w)`; `\w:num. (wt:A->num) ((e':num->A) w)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:B`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_UNIQUE) THEN
  MAP_EVERY EXISTS_TAC [`W:num->bool`; `e:A->num`; `e':num->A`] THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_UL_EXISTS_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `c':num->C` THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FORALL_W_TAC THEN
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV_COPY];
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_CONGR_TAC `V:A->bool`]);;

let TR_TENSOR_DIAGONAL_SUM_SCHEME_SOUND_ANY = prove
 (`!M B (S:(C)tr_tensor_diagonal_sum_scheme) (V:A->bool) G root (wt:A->num) c v.
     tr_tensor_diagonal_sum_scheme M B S /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ (?!v. v IN V /\ root v) /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_sum_scheme_alphabet S) /\
     (!v. v IN V ==> tr_tensor_diagonal_sum_scheme_test S (tr_tensor_diagonal_map_env G c v) (root v) (wt v)) /\
     v IN V
     ==> tr_tensor_diagonal_sum_scheme_total S (c v) = nsum V wt`,
    MAP_EVERY X_GEN_TAC [`M:num`; `B:num`; `S:(C)tr_tensor_diagonal_sum_scheme`; `V:A->bool`; `G:A#num->A#num`;
                       `rt:A->bool`; `wt:A->num`; `c:A->C`; `v0:A`] THEN
  STRIP_TAC THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_sum_scheme]) THEN
  DISCH_THEN(MP_TAC o SPECL [`W:num->bool`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
                             `\w:num. (rt:A->bool) ((e':num->A) w)`; `\w:num. (wt:A->num) ((e':num->A) w)`;
                             `\w:num. (c:A->C) ((e':num->A) w)`; `(e:A->num) v0`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:A->bool`; `W:num->bool`; `e:A->num`; `e':num->A`; `rt:A->bool`]
      TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_EXISTS_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[];
      TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FORALL_W_TAC THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(e':num->A) ((e:A->num) v) = v` SUBST1_TAC THENL
       [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `tr_tensor_diagonal_map_env (tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e')
          (\w. (c:A->C) ((e':num->A) w)) (e v) =
        tr_tensor_diagonal_map_env G c v` SUBST1_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_ENV THEN
        MAP_EVERY EXISTS_TAC [`V:A->bool`; `W:num->bool`; `e':num->A`] THEN ASM_REWRITE_TAC[] THEN
        TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e':num->A) ((e:A->num) v0) = v0` SUBST1_TAC THENL
   [TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_NSUM] THEN
  MATCH_MP_TAC NSUM_EQ THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN ASM_SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_SUM_SCHEME_TO_NUM = prove
 (`!M B (S:(C)tr_tensor_diagonal_sum_scheme).
     tr_tensor_diagonal_sum_scheme M B S
     ==> ?S':(num)tr_tensor_diagonal_sum_scheme.
           tr_tensor_diagonal_sum_scheme M B S' /\
           CARD (tr_tensor_diagonal_sum_scheme_alphabet S') = CARD (tr_tensor_diagonal_sum_scheme_alphabet S)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_sum_scheme] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "valid") (LABEL_TAC "sound")))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_EQUIV_NUM) THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->bool` (X_CHOOSE_THEN `f:C->num` (X_CHOOSE_THEN `f':num->C`
    STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_sum_scheme (W:num->bool)
                (\en r w. tr_tensor_diagonal_sum_scheme_test (S:(C)tr_tensor_diagonal_sum_scheme)
                            (tr_tensor_diagonal_env_map (f':num->C) en) r w)
                (\y. tr_tensor_diagonal_sum_scheme_total S (f' y))` THEN
  REWRITE_TAC[tr_tensor_diagonal_sum_scheme_alphabet; tr_tensor_diagonal_sum_scheme_test;
              tr_tensor_diagonal_sum_scheme_total; TR_TENSOR_DIAGONAL_MAP_ENV_MAP] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_sum_scheme_alphabet (S:(C)tr_tensor_diagonal_sum_scheme)`; `W:num->bool`;
                 `f:C->num`; `f':num->C`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_equiv" with _ -> false)) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `wt:num->num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:C`,`:B`; `:num`,`:C`] TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ALPHA_UNIQUE) THEN
    MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_sum_scheme_alphabet (S:(C)tr_tensor_diagonal_sum_scheme)`;
                          `f:C->num`; `f':num->C`;
                          `\c. !v. v IN V ==> tr_tensor_diagonal_sum_scheme_test (S:(C)tr_tensor_diagonal_sum_scheme)
                                 (tr_tensor_diagonal_map_env G (c:num->C) v) ((rt:num->bool) v) ((wt:num->num) v)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      BETA_TAC THEN REWRITE_TAC[];
      TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_TEST_CONGR_TAC `V:num->bool`;
      USE_THEN "valid" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `wt:num->num`;
                         `c:num->num`; `v0:num`] THEN STRIP_TAC THEN
    USE_THEN "sound" (MP_TAC o SPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `wt:num->num`;
                                      `\v:num. (f':num->C) ((c:num->num) v)`; `v0:num`]) THEN
    ASM_SMT_TAC[]]);;
