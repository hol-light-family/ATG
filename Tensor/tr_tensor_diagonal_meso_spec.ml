(* ------------------------------------------------------------------------- *)
(* Local certification of a mesoscopic partition: the codec of local         *)
(* environments (a label and the four labelled neighbours with their ports), *)
(* the parameters of the mesoscopic scheme and the specification             *)
(* tr_tensor_diagonal_meso_scheme (a separator scheme whose alphabet has a   *)
(* fast codec, with a key and a test of low bit complexity).                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_dsl.ml,                *)
(* Tensor/tr_tensor_diagonal_map.ml,                                         *)
(* Tensor/tr_tensor_diagonal_separator_spec.ml):                             *)
(* - The codec of the ports (the numbers i < 4),                             *)
(*   tr_tensor_diagonal_codec_port, is tr_tensor_diagonal_codec_fin 4. The   *)
(*   codec of the environments, tr_tensor_diagonal_codec_env c, is a product *)
(*   codec, since an environment is a pair (self, neighbours); its domain    *)
(*   is tr_tensor_diagonal_env of the domain of c                            *)
(*   (TR_TENSOR_DIAGONAL_CODEC_ENV).                                         *)
(* - TR_TENSOR_DIAGONAL_CODEC_FAST_ENV assumes the                           *)
(*   validity tr_tensor_diagonal_codec c, as the product and array lemmas    *)
(*   do.                                                                     *)
(* - A scheme is a define_type record (separator scheme, codec) over the     *)
(*   alphabet type, the codec with num bits (as in                           *)
(*   Tensor/tr_tensor_diagonal_soup_fast.ml); the validity                   *)
(*   tr_tensor_diagonal_meso_scheme s P collects the separator scheme        *)
(*   validity, codec validity with domain the alphabet, and three            *)
(*   conditions: the codec is fast, the key is easy, the test is easy.       *)
(*   Derivations over labels use the codec domain as carrier (for the key:   *)
(*   the alphabet; for the test: the environments of the product of names    *)
(*   and alphabet).                                                          *)
(* - That every valid scale has a scheme with alphabet of num is no          *)
(*   predicate: it is the theorem TR_TENSOR_DIAGONAL_SEPARATOR_FAST_MESO of  *)
(*   Tensor/tr_tensor_diagonal_separator_meso.ml.                            *)
(*   TR_TENSOR_DIAGONAL_MESO_SCHEME_TO_NUM transports a scheme over any      *)
(*   alphabet type to num.                                                   *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 29 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_dsl.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_logic.ml";;
needs "Tensor/tr_tensor_diagonal_scale.ml";;
needs "Tensor/tr_tensor_diagonal_separator_spec.ml";;
needs "Tensor/tr_tensor_diagonal_disk_spec.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Environment codec.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_codec_port = new_definition
 `tr_tensor_diagonal_codec_port = tr_tensor_diagonal_codec_fin 4`;;

let tr_tensor_diagonal_codec_env = new_definition
 `tr_tensor_diagonal_codec_env (c:diagonal_codec) =
    tr_tensor_diagonal_codec_prod c
      (tr_tensor_diagonal_codec_pi tr_tensor_diagonal_port
         (\i:num. tr_tensor_diagonal_codec_prod c tr_tensor_diagonal_codec_port))`;;

(* Validity and domains of the codecs of ports and environments.             *)

let TR_TENSOR_DIAGONAL_CODEC_PORT = prove
 (`tr_tensor_diagonal_codec tr_tensor_diagonal_codec_port /\
   tr_tensor_diagonal_codec_dom tr_tensor_diagonal_codec_port = tr_tensor_diagonal_port`,
  REWRITE_TAC[tr_tensor_diagonal_codec_port; TR_TENSOR_DIAGONAL_CODEC_FIN] THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_fin; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; tr_tensor_diagonal_port]);;

let TR_TENSOR_DIAGONAL_CODEC_ENV = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec c
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_env c) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env c) =
         tr_tensor_diagonal_env (tr_tensor_diagonal_codec_dom c)`,
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_codec_env; TR_TENSOR_DIAGONAL_CODEC_PROD;
     TR_TENSOR_DIAGONAL_CODEC_PI; tr_tensor_diagonal_port; FINITE_NUMSEG_LT;
     TR_TENSOR_DIAGONAL_CODEC_PORT];
    REWRITE_TAC[tr_tensor_diagonal_codec_env; tr_tensor_diagonal_env; tr_tensor_diagonal_dart;
                tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_pi;
                TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; TR_TENSOR_DIAGONAL_CODEC_PORT]]);;

let TR_TENSOR_DIAGONAL_CODEC_LEN_PORT = prove
 (`tr_tensor_diagonal_codec_len tr_tensor_diagonal_codec_port = 2`,
  REWRITE_TAC[tr_tensor_diagonal_codec_port; tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_fin;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; CARD_NUMSEG_LT] THEN
  MP_TAC(SPEC `4` TR_TENSOR_DIAGONAL_DSL_CLOG2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `2`)) THEN
  SPEC_TAC(`tr_tensor_diagonal_clog2 4`,`c:num`) THEN
  REWRITE_TAC[ARITH_RULE `4 <= 2 EXP 2`] THEN
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `c <= 2 <=> c = 0 \/ c = 1 \/ c = 2`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_PORT = prove
 (`!w. tr_tensor_diagonal_codec_fast tr_tensor_diagonal_codec_port w 3`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_port`; `w:num`] TR_TENSOR_DIAGONAL_CODEC_FAST_SHORT) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_PORT; TR_TENSOR_DIAGONAL_CODEC_LEN_PORT] THEN ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[ARITH]]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_ENV_IFF = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_env c) w U S k z <=>
     tr_tensor_diagonal_codec_easy c w U S k (\x. FST (z x)) /\
     !i. i < 4
         ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod c tr_tensor_diagonal_codec_port)
               w U S k (\x. SND (z x) i)`,
  REWRITE_TAC[tr_tensor_diagonal_codec_env; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
              TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF; tr_tensor_diagonal_port; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_SELF = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_env c) w U S k z
     ==> tr_tensor_diagonal_codec_easy c w U S k (\x. FST (z x))`,
  SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ENV_IFF]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_NBR = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k z i.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_env c) w U S k z /\ i < 4
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod c tr_tensor_diagonal_codec_port)
           w U S k (\x. SND (z x) i)`,
  SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ENV_IFF]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_ENV = prove
 (`!(c:diagonal_codec) w k.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_env c) w (5 * k + 24)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod (c:diagonal_codec) tr_tensor_diagonal_codec_port) /\
                tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_prod c tr_tensor_diagonal_codec_port) w (k + 3 + 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_PORT] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_PORT; TR_TENSOR_DIAGONAL_CODEC_FAST_PORT];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_pi tr_tensor_diagonal_port
                  (\i:num. tr_tensor_diagonal_codec_prod (c:diagonal_codec) tr_tensor_diagonal_codec_port)) /\
                tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_pi tr_tensor_diagonal_port
                  (\i:num. tr_tensor_diagonal_codec_prod c tr_tensor_diagonal_codec_port)) w
                  (CARD tr_tensor_diagonal_port * ((k + 3 + 1) + 1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_PI; TR_TENSOR_DIAGONAL_CODEC_FAST_PI;
     tr_tensor_diagonal_port; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_port; CARD_NUMSEG_LT]) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `k + 4 * ((k + 3 + 1) + 1) + 1` THEN ASM_SMT_TAC[tr_tensor_diagonal_codec_env;
    tr_tensor_diagonal_port; TR_TENSOR_DIAGONAL_CODEC_FAST_PROD]);;

(* ------------------------------------------------------------------------- *)
(* Parameters of the mesoscopic scheme.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_scale_meso_names = new_definition
 `tr_tensor_diagonal_scale_meso_names s = 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 20)`;;

let tr_tensor_diagonal_scale_meso_shrink = new_definition
 `tr_tensor_diagonal_scale_meso_shrink s = tr_tensor_diagonal_scale_B s (2 * tr_tensor_diagonal_gap)`;;

let tr_tensor_diagonal_scale_meso_size = new_definition
 `tr_tensor_diagonal_scale_meso_size s = tr_tensor_diagonal_scale_B s (10 EXP 950)`;;

let tr_tensor_diagonal_scale_meso_budget = new_definition
 `tr_tensor_diagonal_scale_meso_budget s = tr_tensor_diagonal_scale_B s (10 EXP 100)`;;

let tr_tensor_diagonal_scale_meso_width = new_definition
 `tr_tensor_diagonal_scale_meso_width s = tr_tensor_diagonal_scale_B s 1000`;;

(* ------------------------------------------------------------------------- *)
(* The specification.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_meso_scheme_INDUCT,tr_tensor_diagonal_meso_scheme_RECURSION = define_type
 "tr_tensor_diagonal_meso_scheme =
    tr_tensor_diagonal_mk_meso_scheme ((A)tr_tensor_diagonal_sep_scheme)
                                      ((A->bool)#(num->bool)#(A->num->bool))";;

let tr_tensor_diagonal_meso_scheme_to_sep_scheme = define
 `tr_tensor_diagonal_meso_scheme_to_sep_scheme
    (tr_tensor_diagonal_mk_meso_scheme (S:(B)tr_tensor_diagonal_sep_scheme) c) = S`;;

let tr_tensor_diagonal_meso_scheme_codec = define
 `tr_tensor_diagonal_meso_scheme_codec
    (tr_tensor_diagonal_mk_meso_scheme (S:(B)tr_tensor_diagonal_sep_scheme) c) = c`;;

let tr_tensor_diagonal_meso_scheme = new_definition
 `tr_tensor_diagonal_meso_scheme s (P:(B)tr_tensor_diagonal_meso_scheme) <=>
    tr_tensor_diagonal_sep_scheme (tr_tensor_diagonal_scale_meso_names s)
      (tr_tensor_diagonal_scale_meso_shrink s) (tr_tensor_diagonal_scale_meso_size s)
      (tr_tensor_diagonal_meso_scheme_to_sep_scheme P) /\
    tr_tensor_diagonal_codec (tr_tensor_diagonal_meso_scheme_codec P) /\
    tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_meso_scheme_codec P) =
    tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_meso_scheme_to_sep_scheme P) /\
    tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_meso_scheme_codec P)
      (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_scale_meso_budget s) /\
    tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
      (tr_tensor_diagonal_scale_meso_width s)
      (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_meso_scheme_codec P))
      (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_meso_scheme_codec P))
      (tr_tensor_diagonal_scale_meso_budget s)
      (tr_tensor_diagonal_sep_scheme_key (tr_tensor_diagonal_meso_scheme_to_sep_scheme P)) /\
    tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s)
      (tr_tensor_diagonal_codec_dom
         (tr_tensor_diagonal_codec_env
            (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
               (tr_tensor_diagonal_meso_scheme_codec P))))
      (tr_tensor_diagonal_codec_src
         (tr_tensor_diagonal_codec_env
            (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
               (tr_tensor_diagonal_meso_scheme_codec P))))
      (tr_tensor_diagonal_scale_meso_budget s)
      (tr_tensor_diagonal_sep_scheme_test (tr_tensor_diagonal_meso_scheme_to_sep_scheme P))`;;

(* A scheme over any alphabet type gives one over numbers.                   *)

(* Transport of schemes along bijections of alphabets: auxiliary lemmas.     *)

let TR_TENSOR_DIAGONAL_MESO_BIJ_EQUIV = prove
 (`!(X:A->bool) (Y:B->bool) e. BIJ e X Y ==> ?e'. tr_tensor_diagonal_equiv X Y e e'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN ASM_SMT_TAC[tr_tensor_diagonal_equiv]);;

let TR_TENSOR_DIAGONAL_MESO_FINITE_EQUIV = prove
 (`!X:A->bool. FINITE X ==> ?e e'. tr_tensor_diagonal_equiv X {i:num | i < CARD X} e e'`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_BIJ_NUMSEG; TR_TENSOR_DIAGONAL_MESO_BIJ_EQUIV]);;

let TR_TENSOR_DIAGONAL_MESO_ENV_MAP_IN = prove
 (`!(X:A->bool) (Y:B->bool) f z.
     (!p. p IN X ==> f p IN Y) /\ z IN tr_tensor_diagonal_env X
     ==> tr_tensor_diagonal_env_map f z IN tr_tensor_diagonal_env Y`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_ENV_EQUIV; tr_tensor_diagonal_env_map;
    RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_on_dart;
    TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_MESO_UNIQUE_TRANSPORT = prove
 (`!(V:A->bool) (X:B->bool) (Y:C->bool) e e' P Q.
     tr_tensor_diagonal_equiv X Y e e' /\ tr_tensor_diagonal_unique_labelling V X P /\
     (!c. (!v. v IN V ==> c v IN Y) ==> (Q c <=> P (\v. e' (c v)))) /\
     (!c c'. (!v. v IN V ==> c v = c' v) ==> (P c <=> P c'))
     ==> tr_tensor_diagonal_unique_labelling V Y Q`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_DSPEC_UNIQUE_ALPHABET);;

let TR_TENSOR_DIAGONAL_MESO_SEP_SCHEME_TRANSPORT = prove
 (`!M a K (S:(B)tr_tensor_diagonal_sep_scheme) (Y:C->bool) e e'.
     tr_tensor_diagonal_sep_scheme M a K S /\
     tr_tensor_diagonal_equiv (tr_tensor_diagonal_sep_scheme_alphabet S) Y e e'
     ==> tr_tensor_diagonal_sep_scheme M a K
           (tr_tensor_diagonal_mk_sep_scheme Y
              (\z. tr_tensor_diagonal_sep_scheme_test S
                     (tr_tensor_diagonal_env_map (\p:num#C. FST p,e' (SND p)) z))
              (\y. tr_tensor_diagonal_sep_scheme_key S (e' y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_sep_scheme;
    tr_tensor_diagonal_sep_scheme_alphabet; tr_tensor_diagonal_sep_scheme_test;
    tr_tensor_diagonal_sep_scheme_key; TR_TENSOR_DIAGONAL_MAP_ENV_MAP] THEN
  ABBREV_TAC `X = tr_tensor_diagonal_sep_scheme_alphabet (S:(B)tr_tensor_diagonal_sep_scheme)` THEN
  ABBREV_TAC `ts = tr_tensor_diagonal_sep_scheme_test (S:(B)tr_tensor_diagonal_sep_scheme)` THEN
  ABBREV_TAC `ky = tr_tensor_diagonal_sep_scheme_key (S:(B)tr_tensor_diagonal_sep_scheme)` THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `IMAGE (e:B->C) X` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    UNDISCH_TAC `tr_tensor_diagonal_equiv X (Y:C->bool) (e:B->C) e'` THEN
    REWRITE_TAC[tr_tensor_diagonal_equiv] THEN SET_TAC[];
    ASM_SMT_TAC[tr_tensor_diagonal_equiv];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MESO_UNIQUE_TRANSPORT THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`V:num->bool`; `G:num#num->num#num`; `n:num->num`;
                                  `\v:num. (e':C->B) (c v)`]) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_equiv]]);;

let TR_TENSOR_DIAGONAL_MESO_ENV_SRC = prove
 (`!(d:diagonal_codec) (d':(C->bool)#(B->bool)#(C->B->bool)) (g:C->A).
     tr_tensor_diagonal_codec_idx d' = tr_tensor_diagonal_codec_idx d /\
     (!p j. j IN tr_tensor_diagonal_codec_idx d
            ==> tr_tensor_diagonal_codec_val d' p j = tr_tensor_diagonal_codec_val d (g p) j)
     ==> tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_env d') =
         tr_tensor_diagonal_signals_pull (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_env d))
           (tr_tensor_diagonal_env_map g)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PULL_SRC; tr_tensor_diagonal_codec_src;
    tr_tensor_diagonal_codec_of_fn; tr_tensor_diagonal_codec_env; tr_tensor_diagonal_codec_prod;
    tr_tensor_diagonal_codec_pi; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  MATCH_MP_TAC IMAGE_EQ THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_sum_elim;
    tr_tensor_diagonal_env_map; RESTRICTION; tr_tensor_diagonal_on_dart]);;

let TR_TENSOR_DIAGONAL_MESO_ENV_DOM = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env c) =
     tr_tensor_diagonal_env (tr_tensor_diagonal_codec_dom c)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_env; tr_tensor_diagonal_env; tr_tensor_diagonal_dart;
    tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_pi; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
    tr_tensor_diagonal_codec_port; tr_tensor_diagonal_codec_fin; tr_tensor_diagonal_port]);;

let TR_TENSOR_DIAGONAL_MESO_RESTRICT_SRC = prove
 (`!(c:diagonal_codec) (f:C->A) Y.
     tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_restrict c f Y) =
     tr_tensor_diagonal_signals_pull (tr_tensor_diagonal_codec_src c) f`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_PULL_SRC; tr_tensor_diagonal_codec_src; tr_tensor_diagonal_codec_of_fn;
              tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_MESO_SCHEME_TO_NUM = prove
 (`!s (P:(B)tr_tensor_diagonal_meso_scheme).
     tr_tensor_diagonal_meso_scheme s P
     ==> ?P':(num)tr_tensor_diagonal_meso_scheme.
           tr_tensor_diagonal_meso_scheme s P' /\
           CARD (tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_meso_scheme_to_sep_scheme P')) =
           CARD (tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_meso_scheme_to_sep_scheme P))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `S = tr_tensor_diagonal_meso_scheme_to_sep_scheme (P:(B)tr_tensor_diagonal_meso_scheme)` THEN
  ABBREV_TAC `c = tr_tensor_diagonal_meso_scheme_codec (P:(B)tr_tensor_diagonal_meso_scheme)` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_meso_scheme] THEN STRIP_TAC THEN
  ABBREV_TAC `X = tr_tensor_diagonal_sep_scheme_alphabet (S:(B)tr_tensor_diagonal_sep_scheme)` THEN
  SUBGOAL_THEN `FINITE (X:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_sep_scheme]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:B->num` (X_CHOOSE_TAC `e':num->B`) o
    MATCH_MP TR_TENSOR_DIAGONAL_MESO_FINITE_EQUIV) THEN
  SUBGOAL_THEN `(!y. y IN {i:num | i < CARD (X:B->bool)} ==> (e':num->B) y IN X) /\
                (!y1 y2. y1 IN {i:num | i < CARD (X:B->bool)} /\ y2 IN {i | i < CARD X} /\ e' y1 = e' y2
                         ==> y1 = y2) /\
                (!x. x IN X ==> ?y. y IN {i:num | i < CARD (X:B->bool)} /\ e' y = x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_equiv];
    ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_meso_scheme
                (tr_tensor_diagonal_mk_sep_scheme {i:num | i < CARD (X:B->bool)}
                   (\z. tr_tensor_diagonal_sep_scheme_test (S:(B)tr_tensor_diagonal_sep_scheme)
                          (tr_tensor_diagonal_env_map (\p:num#num. FST p,(e':num->B) (SND p)) z))
                   (\y. tr_tensor_diagonal_sep_scheme_key S (e' y)))
                (tr_tensor_diagonal_codec_restrict (c:(B->bool)#(num->bool)#(B->num->bool)) e'
                   {i:num | i < CARD (X:B->bool)})` THEN
  REWRITE_TAC[tr_tensor_diagonal_meso_scheme_to_sep_scheme; tr_tensor_diagonal_meso_scheme_codec] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MESO_SEP_SCHEME_TRANSPORT THEN EXISTS_TAC `e:B->num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_RESTRICT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
                tr_tensor_diagonal_sep_scheme_alphabet];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_EQUIV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_MESO_RESTRICT_SRC; tr_tensor_diagonal_sep_scheme_key;
      tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PULL THEN
    ASM_SMT_TAC[ETA_AX];
    REWRITE_TAC[tr_tensor_diagonal_sep_scheme_test] THEN
    W(fun (asl,w) -> SUBGOAL_THEN
      `tr_tensor_diagonal_codec_src
         (tr_tensor_diagonal_codec_env
           (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
              (tr_tensor_diagonal_codec_restrict (c:(B->bool)#(num->bool)#(B->num->bool)) e'
                 {i:num | i < CARD (X:B->bool)}))) =
       tr_tensor_diagonal_signals_pull
         (tr_tensor_diagonal_codec_src
           (tr_tensor_diagonal_codec_env
             (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s)) c)))
         (tr_tensor_diagonal_env_map (\p:num#num. FST p,(e':num->B) (SND p)))` SUBST1_TAC) THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MESO_ENV_SRC; tr_tensor_diagonal_codec_prod;
       tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_PULL THEN
    EXISTS_TAC
     `tr_tensor_diagonal_codec_dom
        (tr_tensor_diagonal_codec_env
          (tr_tensor_diagonal_codec_prod
             (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
             (c:(B->bool)#(num->bool)#(B->num->bool))))` THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MESO_ENV_DOM;
      TR_TENSOR_DIAGONAL_MESO_ENV_MAP_IN; tr_tensor_diagonal_codec_prod;
      tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_CROSS];
    REWRITE_TAC[tr_tensor_diagonal_sep_scheme_alphabet; CARD_NUMSEG_LT]]);;
