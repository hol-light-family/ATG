(* ------------------------------------------------------------------------- *)
(* Compiling block rules with aggregates to local tests: at a connected      *)
(* partition led by an injective naming, a header per block uniquely         *)
(* determined by equations on block totals is replicated on the vertices of  *)
(* the block and the totals are certified by sum schemes on the blocks       *)
(* (masked environments ignore the edges leaving the block):                 *)
(* TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_COMPILE.                               *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_map.ml,                *)
(* Tensor/tr_tensor_diagonal_separator_spec.ml and                           *)
(* Tensor/tr_tensor_diagonal_separator_progress.ml):                         *)
(* - The vertices are a set V of a type A; the names n v and the blocks p v  *)
(*   are numbers; environments are those of Tensor/tr_tensor_diagonal_map.ml *)
(*   (canonical pairs (self, neighbours), RESTRICTION to the ports).         *)
(*   tr_tensor_diagonal_separator_block_mask keeps this canonical form.      *)
(* - The headers and the states have explicit carriers: sets Hs of a type H  *)
(*   and Sts of a type Y. A system (a weight and a check) is a define_type   *)
(*   record (H,Y)tr_tensor_diagonal_separator_block_system with validity     *)
(*   tr_tensor_diagonal_separator_block_system B R (the weight is at most    *)
(*   B, for all environments and states).                                    *)
(* - The functions Y->num passed to the check are given in canonical form    *)
(*   RESTRICTION Sts (both in tr_tensor_diagonal_separator_block_solution    *)
(*   and in tr_tensor_diagonal_separator_block_test), so the check only      *)
(*   sees their values on the state carrier.                                 *)
(* - The labels are the set                                                  *)
(*   tr_tensor_diagonal_separator_block_label S Hs Sts =                     *)
(*   Hs CROSS cartesian_product Sts (alphabet of S): headers in Hs and       *)
(*   certificate families EXTENSIONAL on Sts.                                *)
(*   tr_tensor_diagonal_separator_block_test quantifies over the states in   *)
(*   Sts.                                                                    *)
(* - tr_tensor_diagonal_separator_block_checks, _block_on_fiber,             *)
(*   _block_tot, _block_solution, _block_valid take the vertex set V;        *)
(*   _block_solution takes M (its conditions are those for i < M) and Sts.   *)
(*   Existential uniqueness of functions (headers h on the numbers below M,  *)
(*   certificates a on V, labellings c on V) is                              *)
(*   tr_tensor_diagonal_unique_labelling on the numbers below M, resp. V,    *)
(*   with values in Hs, the alphabet, resp. the label set.                   *)
(* - The typing hypotheses are explicit: FINITE V, the map validity          *)
(*   tr_tensor_diagonal_map V G, validity of the sum scheme                  *)
(*   (tr_tensor_diagonal_sum_scheme M B S) and of the system, n v < M and    *)
(*   p v < M on V where the size of the blocks matters, and the typing of    *)
(*   certificates and labels. Injectivity of n is on V.                      *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_separator_progress.ml";;
needs "Tensor/tr_tensor_diagonal_separator_tree.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Masked environments.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_block_mask = new_definition
 `tr_tensor_diagonal_separator_block_mask (e:(num#H)#(num->(num#H)#num)) =
    (SND (FST e),
     RESTRICTION tr_tensor_diagonal_port
       (\t. if FST (FST (SND e t)) = FST (FST e)
            then (SND (FST (SND e t)), SND (SND e t))
            else (SND (FST e), t)))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_MASKED = prove
 (`!(G:A#num->A#num) (p:A->num) (L:A->H) i x.
     p x = i
     ==> tr_tensor_diagonal_separator_block_mask (tr_tensor_diagonal_map_env G (\v. p v,L v) x) =
         tr_tensor_diagonal_map_env (tr_tensor_diagonal_map_induce G (\v. p v = i)) L x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_block_mask; tr_tensor_diagonal_map_env; PAIR_EQ;
    FUN_EQ_THM; RESTRICTION; tr_tensor_diagonal_port; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_on_dart; tr_tensor_diagonal_map_induce]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_ROOT = prove
 (`!(V:A->bool) G (n:A->num) p i x.
     (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v) /\
     tr_tensor_diagonal_separator_led V G n p /\ x IN V /\ p x = i
     ==> ?!y. (y IN V /\ p y = i) /\ n y = p y`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_led]);;

(* ------------------------------------------------------------------------- *)
(* Aggregates certified by a sum scheme on each block.                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_block_checks = new_definition
 `tr_tensor_diagonal_separator_block_checks (S:(C)tr_tensor_diagonal_sum_scheme) (V:A->bool) G
     (n:A->num) (p:A->num) (w:A->num) (a:A->C) <=>
    !v. v IN V
        ==> tr_tensor_diagonal_sum_scheme_test S
              (tr_tensor_diagonal_separator_block_mask (tr_tensor_diagonal_map_env G (\v. p v,a v) v))
              (n v = p v) (w v)`;;

let tr_tensor_diagonal_separator_block_on_fiber = new_definition
 `tr_tensor_diagonal_separator_block_on_fiber (S:(C)tr_tensor_diagonal_sum_scheme) (V:A->bool) G
     (n:A->num) (p:A->num) (w:A->num) i (b:A->C) <=>
    !x. x IN V /\ p x = i
        ==> tr_tensor_diagonal_sum_scheme_test S
              (tr_tensor_diagonal_map_env (tr_tensor_diagonal_map_induce G (\v. p v = i)) b x)
              (n x = p x) (w x)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_CHECKS_IFF = prove
 (`!(S:(C)tr_tensor_diagonal_sum_scheme) (V:A->bool) G n p w a.
     tr_tensor_diagonal_separator_block_checks S V G n p w a <=>
     !i. tr_tensor_diagonal_separator_block_on_fiber S V G n p w i a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_block_checks; tr_tensor_diagonal_separator_block_on_fiber] THEN
  EQ_TAC THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_MASKED]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_GLUE = prove
 (`!(V:A->bool) (X:B->bool) (p:A->I) P.
     (!i. tr_tensor_diagonal_unique_labelling {v | v IN V /\ p v = i} X (P i)) /\
     (!i c c'. (!v. v IN V /\ p v = i ==> c v = c' v) ==> (P i c <=> P i c'))
     ==> tr_tensor_diagonal_unique_labelling V X (\c. !i. P i c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_unique_labelling; IN_ELIM_THM; SKOLEM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `cc:I->A->B`) ASSUME_TAC) THEN
  EXISTS_TAC `\v. (cc:I->A->B) ((p:A->I) v) v` THEN
  SUBGOAL_THEN `!i. (P:I->(A->B)->bool) i (\v. (cc:I->A->B) ((p:A->I) v) v) <=> P i (cc i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_MAP = prove
 (`!(V:A->bool) G (p:A->num) i.
     tr_tensor_diagonal_map V G
     ==> tr_tensor_diagonal_map {v | v IN V /\ p v = i} (tr_tensor_diagonal_map_induce G (\v. p v = i))`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_INDUCE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_CARD = prove
 (`!(V:A->bool) (n:A->num) (p:A->num) M i.
     FINITE V /\ (!v. v IN V ==> n v < M) /\ (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v)
     ==> CARD {v | v IN V /\ p v = i} <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:A->num`; `{v:A | v IN V /\ (p:A->num) v = i}`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN MATCH_MP_TAC CARD_SUBSET THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_PRECONN = prove
 (`!(V:A->bool) G (n:A->num) p i.
     tr_tensor_diagonal_separator_led V G n p
     ==> tr_tensor_diagonal_map_preconn {v | v IN V /\ p v = i}
           (tr_tensor_diagonal_map_induce G (\v. p v = i))`,
  REWRITE_TAC[tr_tensor_diagonal_separator_led; tr_tensor_diagonal_map_part] THEN SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_CHK = prove
 (`!M B (S:(C)tr_tensor_diagonal_sum_scheme) (V:A->bool) G n p w.
     tr_tensor_diagonal_sum_scheme M B S /\ FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> n v < M) /\ (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v) /\
     tr_tensor_diagonal_separator_led V G n p /\ (!v. v IN V ==> w v <= B)
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_sum_scheme_alphabet S)
           (\a. tr_tensor_diagonal_separator_block_checks S V G n p w a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_CHECKS_IFF] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_GLUE THEN EXISTS_TAC `p:A->num` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `?x:A. x IN V /\ (p:A->num) x = i` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`M:num`; `B:num`; `S:(C)tr_tensor_diagonal_sum_scheme`;
                     `{v | v IN V /\ (p:A->num) v = i}`;
                     `tr_tensor_diagonal_map_induce (G:A#num->A#num) (\v. (p:A->num) v = i)`;
                     `\v:A. (n:A->num) v = p v`; `w:A->num`] TR_TENSOR_DIAGONAL_SUM_SCHEME_VALID_ANY) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_MAP; TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_PRECONN;
                     IN_ELIM_THM] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
          MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_CARD THEN
          EXISTS_TAC `n:A->num` THEN ASM_REWRITE_TAC[];
          ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_ROOT]];
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
        REWRITE_TAC[tr_tensor_diagonal_separator_block_on_fiber; IN_ELIM_THM]];
      REWRITE_TAC[tr_tensor_diagonal_unique_labelling; IN_ELIM_THM;
                  tr_tensor_diagonal_separator_block_on_fiber] THEN
      ASM_SMT_TAC[]];
    REWRITE_TAC[tr_tensor_diagonal_separator_block_on_fiber] THEN REPEAT STRIP_TAC THEN
    EQ_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR THEN
    EXISTS_TAC `{v | v IN V /\ (p:A->num) v = i}` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_MAP; IN_ELIM_THM]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TOTAL = prove
 (`!M B (S:(C)tr_tensor_diagonal_sum_scheme) (V:A->bool) G n p w a v.
     tr_tensor_diagonal_sum_scheme M B S /\ FINITE V /\ tr_tensor_diagonal_map V G /\
     (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v) /\
     tr_tensor_diagonal_separator_led V G n p /\
     (!v. v IN V ==> a v IN tr_tensor_diagonal_sum_scheme_alphabet S) /\
     tr_tensor_diagonal_separator_block_checks S V G n p w a /\ v IN V
     ==> tr_tensor_diagonal_sum_scheme_total S (a v) =
         nsum V (\u. if p u = p v then w u else 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NSUM_RESTRICT_SET] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_SUM_SCHEME_SOUND_ANY THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `B:num`;
     `tr_tensor_diagonal_map_induce (G:A#num->A#num) (\u. (p:A->num) u = p v)`;
     `\u:A. (n:A->num) u = p u`] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_MAP; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_ROOT];
    UNDISCH_TAC `tr_tensor_diagonal_separator_block_checks (S:(C)tr_tensor_diagonal_sum_scheme) (V:A->bool) G n p w a` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_CHECKS_IFF; tr_tensor_diagonal_separator_block_on_fiber] THEN
    SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Systems of equations for the headers.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_block_system_INDUCT,tr_tensor_diagonal_separator_block_system_RECURSION =
  define_type
 "tr_tensor_diagonal_separator_block_system =
    tr_tensor_diagonal_separator_block_mk_system
      ((num#H)#(num->(num#H)#num)->Y->num) (num->H->(Y->num)->bool)";;

let tr_tensor_diagonal_separator_block_system_weight = define
 `tr_tensor_diagonal_separator_block_system_weight
    (tr_tensor_diagonal_separator_block_mk_system (wt:(num#H)#(num->(num#H)#num)->Y->num) ck) = wt`;;

let tr_tensor_diagonal_separator_block_system_check = define
 `tr_tensor_diagonal_separator_block_system_check
    (tr_tensor_diagonal_separator_block_mk_system (wt:(num#H)#(num->(num#H)#num)->Y->num) ck) = ck`;;

let tr_tensor_diagonal_separator_block_system = new_definition
 `tr_tensor_diagonal_separator_block_system B (R:(H,Y)tr_tensor_diagonal_separator_block_system) <=>
    !e s. tr_tensor_diagonal_separator_block_system_weight R e s <= B`;;

let tr_tensor_diagonal_separator_block_pay = new_definition
 `tr_tensor_diagonal_separator_block_pay (R:(H,Y)tr_tensor_diagonal_separator_block_system)
     (G:A#num->A#num) (p:A->num) (a:A->H) s v =
    tr_tensor_diagonal_separator_block_system_weight R (tr_tensor_diagonal_map_env G (\u. p u,a u) v) s`;;

let tr_tensor_diagonal_separator_block_tot = new_definition
 `tr_tensor_diagonal_separator_block_tot (R:(H,Y)tr_tensor_diagonal_separator_block_system)
     (V:A->bool) G (p:A->num) (a:A->H) i s =
    nsum V (\v. if p v = i then tr_tensor_diagonal_separator_block_pay R G p a s v else 0)`;;

let tr_tensor_diagonal_separator_block_solution = new_definition
 `tr_tensor_diagonal_separator_block_solution M (Sts:Y->bool)
     (R:(H,Y)tr_tensor_diagonal_separator_block_system) (V:A->bool) G (p:A->num) (h:num->H) <=>
    !i. i < M
        ==> tr_tensor_diagonal_separator_block_system_check R i (h i)
              (RESTRICTION Sts (tr_tensor_diagonal_separator_block_tot R V G p (\v. h (p v)) i))`;;

(* ------------------------------------------------------------------------- *)
(* Labels, the local test and valid labellings.                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_block_label = new_definition
 `tr_tensor_diagonal_separator_block_label (S:(C)tr_tensor_diagonal_sum_scheme) (Hs:H->bool) (Sts:Y->bool) =
    Hs CROSS cartesian_product Sts (\s. tr_tensor_diagonal_sum_scheme_alphabet S)`;;

(* The environment of (block name, header) pairs.                            *)
let tr_tensor_diagonal_separator_block_head = new_definition
 `tr_tensor_diagonal_separator_block_head (e:(num#num#H#(Y->C))#(num->(num#num#H#(Y->C))#num)) =
    tr_tensor_diagonal_env_map (\r:num#num#H#(Y->C). FST (SND r),FST (SND (SND r))) e`;;

let tr_tensor_diagonal_separator_block_test = new_definition
 `tr_tensor_diagonal_separator_block_test (S:(C)tr_tensor_diagonal_sum_scheme) (Sts:Y->bool)
     (R:(H,Y)tr_tensor_diagonal_separator_block_system)
     (e:(num#num#H#(Y->C))#(num->(num#num#H#(Y->C))#num)) <=>
    (!t. t < 4 /\
         FST (FST (SND (tr_tensor_diagonal_separator_block_head e) t)) =
         FST (FST (tr_tensor_diagonal_separator_block_head e))
         ==> SND (FST (tr_tensor_diagonal_separator_block_head e)) =
             SND (FST (SND (tr_tensor_diagonal_separator_block_head e) t))) /\
    (!s. s IN Sts
         ==> tr_tensor_diagonal_sum_scheme_test S
               (tr_tensor_diagonal_separator_block_mask
                  (tr_tensor_diagonal_env_map (\r:num#num#H#(Y->C). FST (SND r),SND (SND (SND r)) s) e))
               (FST (FST e) = FST (FST (tr_tensor_diagonal_separator_block_head e)))
               (tr_tensor_diagonal_separator_block_system_weight R (tr_tensor_diagonal_separator_block_head e) s)) /\
    tr_tensor_diagonal_separator_block_system_check R
      (FST (FST (tr_tensor_diagonal_separator_block_head e)))
      (SND (FST (tr_tensor_diagonal_separator_block_head e)))
      (RESTRICTION Sts (\s. tr_tensor_diagonal_sum_scheme_total S (SND (SND (SND (FST e))) s)))`;;

let tr_tensor_diagonal_separator_block_valid = new_definition
 `tr_tensor_diagonal_separator_block_valid (S:(C)tr_tensor_diagonal_sum_scheme) (Sts:Y->bool)
     (R:(H,Y)tr_tensor_diagonal_separator_block_system) (V:A->bool) G (n:A->num) (p:A->num)
     (c:A->H#(Y->C)) <=>
    !v. v IN V
        ==> tr_tensor_diagonal_separator_block_test S Sts R
              (tr_tensor_diagonal_map_env G (\u. n u,p u,c u) v)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TEST_ENV = prove
 (`!(S:(C)tr_tensor_diagonal_sum_scheme) (Sts:Y->bool) (R:(H,Y)tr_tensor_diagonal_separator_block_system)
    (G:A#num->A#num) (n:A->num) (p:A->num) (c:A->H#(Y->C)) v.
    tr_tensor_diagonal_separator_block_test S Sts R (tr_tensor_diagonal_map_env G (\u. n u,p u,c u) v) <=>
    (!t. t < 4 /\ p (FST (G (v,t))) = p v ==> FST (c v) = FST (c (FST (G (v,t))))) /\
    (!s. s IN Sts ==> tr_tensor_diagonal_sum_scheme_test S
           (tr_tensor_diagonal_separator_block_mask (tr_tensor_diagonal_map_env G (\u. p u,SND (c u) s) v))
           (n v = p v)
           (tr_tensor_diagonal_separator_block_pay R G p (\u. FST (c u)) s v)) /\
    tr_tensor_diagonal_separator_block_system_check R (p v) (FST (c v))
      (RESTRICTION Sts (\s. tr_tensor_diagonal_sum_scheme_total S (SND (c v) s)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_block_test; tr_tensor_diagonal_separator_block_head;
              TR_TENSOR_DIAGONAL_MAP_ENV_MAP; tr_tensor_diagonal_separator_block_pay;
              TR_TENSOR_DIAGONAL_MAP_ENV_SELF] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_ENV_NBR]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_VALID_AGREE = prove
 (`!(S:(C)tr_tensor_diagonal_sum_scheme) (Sts:Y->bool) (R:(H,Y)tr_tensor_diagonal_separator_block_system)
     (V:A->bool) G n p c x y.
     tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_separator_block_valid S Sts R V G n p c /\
     tr_tensor_diagonal_separator_led V G n p /\ x IN V /\ y IN V /\ p x = p y
     ==> FST (c x) = FST (c y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{v | v IN V /\ (p:A->num) v = p y}`;
                 `tr_tensor_diagonal_map_induce (G:A#num->A#num) (\v. (p:A->num) v = p y)`;
                 `\v:A. FST ((c:A->H#(Y->C)) v)`; `x:A`; `y:A`] TR_TENSOR_DIAGONAL_MAP_REACH_CONST) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_MAP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `n:A->num`; `p:A->num`; `(p:A->num) y`]
           TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_FIBER_PRECONN) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_map_preconn];
    REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART; IN_ELIM_THM] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_map_induce; tr_tensor_diagonal_separator_block_valid;
      TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TEST_ENV]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_VALID_CHK = prove
 (`!(S:(C)tr_tensor_diagonal_sum_scheme) (Sts:Y->bool) (R:(H,Y)tr_tensor_diagonal_separator_block_system)
     (V:A->bool) G n p c s.
     tr_tensor_diagonal_separator_block_valid S Sts R V G n p c /\ s IN Sts
     ==> tr_tensor_diagonal_separator_block_checks S V G n p
           (tr_tensor_diagonal_separator_block_pay R G p (\v. FST (c v)) s) (\v. SND (c v) s)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_block_valid;
    TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TEST_ENV; tr_tensor_diagonal_separator_block_checks]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_PAY_CONGR = prove
 (`!(R:(H,Y)tr_tensor_diagonal_separator_block_system) (V:A->bool) G (p:A->num) a a' s v.
     tr_tensor_diagonal_map V G /\ v IN V /\ (!u. u IN V ==> a u = a' u)
     ==> tr_tensor_diagonal_separator_block_pay R G p a s v =
         tr_tensor_diagonal_separator_block_pay R G p a' s v`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_block_pay;
    TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_LABEL_IN = prove
 (`!(S:(C)tr_tensor_diagonal_sum_scheme) (Hs:H->bool) (Sts:Y->bool) x.
     x IN tr_tensor_diagonal_separator_block_label S Hs Sts
     ==> FST x IN Hs /\ (!s. s IN Sts ==> SND x s IN tr_tensor_diagonal_sum_scheme_alphabet S) /\
         EXTENSIONAL Sts (SND x)`,
  REWRITE_TAC[tr_tensor_diagonal_separator_block_label; FORALL_PAIR_THM; IN_CROSS;
              IN_CARTESIAN_PRODUCT] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TOT_PAY = prove
 (`!M B (S:(C)tr_tensor_diagonal_sum_scheme) (Sts:Y->bool) (R:(H,Y)tr_tensor_diagonal_separator_block_system)
     (V:A->bool) G n p c h v0.
     tr_tensor_diagonal_sum_scheme M B S /\ FINITE V /\ tr_tensor_diagonal_map V G /\
     (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v) /\
     tr_tensor_diagonal_separator_led V G n p /\
     (!v s. v IN V /\ s IN Sts ==> SND (c v) s IN tr_tensor_diagonal_sum_scheme_alphabet S) /\
     tr_tensor_diagonal_separator_block_valid S Sts R V G n p c /\
     (!v. v IN V ==> FST ((c:A->H#(Y->C)) v) = h (p v)) /\ v0 IN V
     ==> RESTRICTION Sts (\s. tr_tensor_diagonal_sum_scheme_total S (SND (c v0) s)) =
         RESTRICTION Sts (tr_tensor_diagonal_separator_block_tot R V G p (\v. h (p v)) (p v0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN X_GEN_TAC `s:Y` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`M:num`; `B:num`; `S:(C)tr_tensor_diagonal_sum_scheme`; `V:A->bool`; `G:A#num->A#num`;
                 `n:A->num`; `p:A->num`;
                 `tr_tensor_diagonal_separator_block_pay (R:(H,Y)tr_tensor_diagonal_separator_block_system) G p
                    (\v:A. FST ((c:A->H#(Y->C)) v)) s`;
                 `\v:A. SND ((c:A->H#(Y->C)) v) (s:Y)`; `v0:A`] TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TOTAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_VALID_CHK]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_separator_block_tot; NSUM_EQ;
    TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_PAY_CONGR]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_VALID_SOLUTION = prove
 (`!M B (S:(C)tr_tensor_diagonal_sum_scheme) (Hs:H->bool) (Sts:Y->bool)
     (R:(H,Y)tr_tensor_diagonal_separator_block_system) (V:A->bool) G n p c.
     tr_tensor_diagonal_sum_scheme M B S /\ FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_separator_block_label S Hs Sts) /\
     tr_tensor_diagonal_separator_block_valid S Sts R V G n p c /\
     (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v) /\
     tr_tensor_diagonal_separator_led V G n p /\
     (?h. (!i. i < M ==> h i IN Hs) /\ tr_tensor_diagonal_separator_block_solution M Sts R V G p h)
     ==> ?h. (!i. i < M ==> h i IN Hs) /\
             tr_tensor_diagonal_separator_block_solution M Sts R V G p h /\
             (!v. v IN V ==> FST (c v) = h (p v))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:num->H` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `h = \i. if ?v. v IN V /\ (p:A->num) v = i
                      then FST ((c:A->H#(Y->C)) (@v. v IN V /\ p v = i)) else (h0:num->H) i` THEN
  SUBGOAL_THEN `!v. v IN V ==> FST ((c:A->H#(Y->C)) v) = (h:num->H) ((p:A->num) v)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_VALID_AGREE]; ALL_TAC] THEN
  EXISTS_TAC `h:num->H` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_LABEL_IN]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_block_solution] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `?v:A. v IN V /\ (p:A->num) v = i` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v0:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_THEN `(p:A->num) v0 = i` (SUBST_ALL_TAC o SYM) THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TOT_PAY) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_LABEL_IN;
      tr_tensor_diagonal_separator_block_valid;
      TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TEST_ENV];
    SUBGOAL_THEN `(h:num->H) i = h0 i` SUBST1_TAC THENL
     [EXPAND_TAC "h" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `tr_tensor_diagonal_separator_block_tot (R:(H,Y)tr_tensor_diagonal_separator_block_system)
                    (V:A->bool) G p (\v. (h:num->H) (p v)) i =
                  tr_tensor_diagonal_separator_block_tot R V G p (\v. (h0:num->H) (p v)) i`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[FUN_EQ_THM; tr_tensor_diagonal_separator_block_tot; NSUM_EQ];
      ASM_SMT_TAC[tr_tensor_diagonal_separator_block_solution]]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_CHECKS_WT_CONGR = prove
 (`!(S:(C)tr_tensor_diagonal_sum_scheme) (V:A->bool) G n p w w' a.
     (!v. v IN V ==> w v = w' v)
     ==> (tr_tensor_diagonal_separator_block_checks S V G n p w a <=>
          tr_tensor_diagonal_separator_block_checks S V G n p w' a)`,
  REWRITE_TAC[tr_tensor_diagonal_separator_block_checks] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_COMPILE = prove
 (`!M B (S:(C)tr_tensor_diagonal_sum_scheme) (Hs:H->bool) (Sts:Y->bool)
     (R:(H,Y)tr_tensor_diagonal_separator_block_system) (V:A->bool) G n p.
     tr_tensor_diagonal_sum_scheme M B S /\ tr_tensor_diagonal_separator_block_system B R /\
     FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> n v < M) /\ (!v. v IN V ==> p v < M) /\
     (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v) /\
     tr_tensor_diagonal_separator_led V G n p /\
     tr_tensor_diagonal_unique_labelling {i | i < M} Hs
       (\h. tr_tensor_diagonal_separator_block_solution M Sts R V G p h)
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_separator_block_label S Hs Sts)
           (\c. tr_tensor_diagonal_separator_block_valid S Sts R V G n p c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_diagonal_unique_labelling]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->H` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!s:Y. ?a:A->C. (!v. v IN V ==> a v IN tr_tensor_diagonal_sum_scheme_alphabet S) /\
            tr_tensor_diagonal_separator_block_checks S V G n p
              (tr_tensor_diagonal_separator_block_pay R G p (\v. (h:num->H) (p v)) s) a /\
            (!a'. (!v. v IN V ==> a' v IN tr_tensor_diagonal_sum_scheme_alphabet S) /\
                  tr_tensor_diagonal_separator_block_checks S V G n p
                    (tr_tensor_diagonal_separator_block_pay R G p (\v. h (p v)) s) a'
                  ==> !v. v IN V ==> a' v = a v)`
  MP_TAC THENL
   [X_GEN_TAC `s:Y` THEN
    MP_TAC(ISPECL [`M:num`; `B:num`; `S:(C)tr_tensor_diagonal_sum_scheme`; `V:A->bool`; `G:A#num->A#num`;
                   `n:A->num`; `p:A->num`;
                   `tr_tensor_diagonal_separator_block_pay (R:(H,Y)tr_tensor_diagonal_separator_block_system) G p
                      (\v:A. (h:num->H) (p v)) (s:Y)`] TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_CHK) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_unique_labelling; tr_tensor_diagonal_separator_block_system;
      tr_tensor_diagonal_separator_block_pay];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:Y->A->C` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "Au")) o REWRITE_RULE[FORALL_AND_THM])) THEN
  REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
  EXISTS_TAC `\v:A. ((h:num->H) ((p:A->num) v), RESTRICTION (Sts:Y->bool) (\s. (A:Y->A->C) s v))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_separator_block_label; IN_CROSS; IN_CARTESIAN_PRODUCT; IN;
     RESTRICTION_IN_EXTENSIONAL;
     RESTRICTION];
    REWRITE_TAC[tr_tensor_diagonal_separator_block_valid; TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TEST_ENV] THEN
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      X_GEN_TAC `s:Y` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      ASM_SMT_TAC[tr_tensor_diagonal_separator_block_checks];
      SUBGOAL_THEN
       `RESTRICTION (Sts:Y->bool) (\s. tr_tensor_diagonal_sum_scheme_total (S:(C)tr_tensor_diagonal_sum_scheme)
           (RESTRICTION Sts (\s. (A:Y->A->C) s v) s)) =
        RESTRICTION Sts (tr_tensor_diagonal_separator_block_tot (R:(H,Y)tr_tensor_diagonal_separator_block_system)
           (V:A->bool) G p (\v. (h:num->H) (p v)) (p v))`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RESTRICTION; FUN_EQ_THM; tr_tensor_diagonal_separator_block_tot;
          TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_TOTAL];
        ASM_SMT_TAC[tr_tensor_diagonal_separator_block_solution]]];
    ALL_TAC] THEN
  X_GEN_TAC `c:A->H#(Y->C)` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_VALID_SOLUTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:num->H` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h':num->H` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!v. v IN V ==> FST ((c:A->H#(Y->C)) v) = (h:num->H) ((p:A->num) v)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `v:A` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `s:Y` THEN COND_CASES_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `(c:A->H#(Y->C)) v IN tr_tensor_diagonal_separator_block_label (S:(C)tr_tensor_diagonal_sum_scheme) Hs Sts`
    MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_LABEL_IN) THEN
    REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
  REMOVE_THEN "Au" (MP_TAC o SPECL [`s:Y`; `\v:A. SND ((c:A->H#(Y->C)) v) (s:Y)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `v:A`) THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_LABEL_IN]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_VALID_CHK) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_CHECKS_WT_CONGR;
    TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_PAY_CONGR]);;

