(* ------------------------------------------------------------------------- *)
(* Exposing a derivation as a finite family of local constraints with a      *)
(* unique solution at each input (wire plans), and the realization loom: a   *)
(* horizontal and vertical word system whose intersection conditions force a *)
(* witness, carrying its labels and weight.                                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_dsl.ml):               *)
(* - A reference has the sum type bool+(B+num) (a truth value, a position    *)
(*   in Ix or a number below k); the references used by a plan lie in        *)
(*   tr_tensor_diagonal_wire_plan_ref Ix k.                                  *)
(* - A wire plan is a record (arg, op, out, trace) of type                   *)
(*   (B,J)tr_tensor_diagonal_wire_plan (projections                          *)
(*   tr_tensor_diagonal_wire_plan_arg, _op, _out, _trace), with the validity *)
(*   predicate tr_tensor_diagonal_wire_plan Ix Jx w k P (references in       *)
(*   range, traces EXTENSIONAL on the k auxiliary bits, the trace the only   *)
(*   solution of the gate equations). A gate reads its MAX 4 w inputs        *)
(*   through the vector that is F from MAX 4 w on.                           *)
(* - A realization loom is a record (word set, ok, bit, score, row, col)     *)
(*   over a label type A and a word type W (projections                      *)
(*   tr_tensor_diagonal_realization_loom_word, _ok, _bit, _score, _row,      *)
(*   _col), with validity tr_tensor_diagonal_realization_loom X b lab wt n m *)
(*   L (indices are bounded numbers, and rows and columns are EXTENSIONAL).  *)
(*   The words are a finite set, the first component of the record; the      *)
(*   loom of TR_TENSOR_DIAGONAL_CODEC_FAST_LOOM has words in num.            *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 34 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_dsl_logic.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_lift.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_arithmetic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Wire plans.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_wire_plan_ref = new_definition
 `tr_tensor_diagonal_wire_plan_ref (Ix:B->bool) k =
    IMAGE INL (:bool) UNION IMAGE (\i. INR (INL i)) Ix UNION
    IMAGE (\l. INR (INR l)) {l:num | l < k}`;;

let tr_tensor_diagonal_wire_plan_read = new_definition
 `tr_tensor_diagonal_wire_plan_read (u:B->bool) (t:num->bool) =
    tr_tensor_diagonal_sum_elim (\b:bool. b) (tr_tensor_diagonal_sum_elim u t)`;;

let tr_tensor_diagonal_wire_plan_INDUCT,tr_tensor_diagonal_wire_plan_RECURSION = define_type
 "tr_tensor_diagonal_wire_plan =
    tr_tensor_diagonal_mk_wire_plan (num->num->bool+(B+num))
                                    (num->(num->bool)->bool)
                                    (J->bool+(B+num))
                                    ((B->bool)->num->bool)";;

let tr_tensor_diagonal_wire_plan_arg = define
 `tr_tensor_diagonal_wire_plan_arg (tr_tensor_diagonal_mk_wire_plan (a:num->num->bool+(B+num)) op
                      (out:J->bool+(B+num)) tr) = a`;;

let tr_tensor_diagonal_wire_plan_op = define
 `tr_tensor_diagonal_wire_plan_op (tr_tensor_diagonal_mk_wire_plan (a:num->num->bool+(B+num)) op
                     (out:J->bool+(B+num)) tr) = op`;;

let tr_tensor_diagonal_wire_plan_out = define
 `tr_tensor_diagonal_wire_plan_out (tr_tensor_diagonal_mk_wire_plan (a:num->num->bool+(B+num)) op
                      (out:J->bool+(B+num)) tr) = out`;;

let tr_tensor_diagonal_wire_plan_trace = define
 `tr_tensor_diagonal_wire_plan_trace (tr_tensor_diagonal_mk_wire_plan (a:num->num->bool+(B+num)) op
                        (out:J->bool+(B+num)) tr) = tr`;;

let tr_tensor_diagonal_wire_plan = new_definition
 `tr_tensor_diagonal_wire_plan (Ix:B->bool) (Jx:J->bool) w k P <=>
    (!i j. i < k /\ j < MAX 4 w ==> tr_tensor_diagonal_wire_plan_arg P i j IN tr_tensor_diagonal_wire_plan_ref Ix k) /\
    (!j. j IN Jx ==> tr_tensor_diagonal_wire_plan_out P j IN tr_tensor_diagonal_wire_plan_ref Ix k) /\
    (!u. EXTENSIONAL {i | i < k} (tr_tensor_diagonal_wire_plan_trace P u)) /\
    (!u t. EXTENSIONAL {i | i < k} t
           ==> (t = tr_tensor_diagonal_wire_plan_trace P u <=>
                !i. i < k
                    ==> t i = tr_tensor_diagonal_wire_plan_op P i
                                (\j. if j < MAX 4 w
                                     then tr_tensor_diagonal_wire_plan_read u t
                                            (tr_tensor_diagonal_wire_plan_arg P i j)
                                     else F)))`;;

let tr_tensor_diagonal_wire_plan_eval = new_definition
 `tr_tensor_diagonal_wire_plan_eval (P:(B,J)tr_tensor_diagonal_wire_plan) u j =
    tr_tensor_diagonal_wire_plan_read u (tr_tensor_diagonal_wire_plan_trace P u) (tr_tensor_diagonal_wire_plan_out P j)`;;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_TRACE = prove
 (`!w (U:A->bool) S k D.
     tr_tensor_diagonal_makes w U S k D
     ==> ?L (N:num->num) (inp:num->num->A->bool) (G:num->(num->bool)->bool).
           L <= k /\
           (!m. m < L
                ==> N m <= MAX 4 w /\
                    !t. t < N m
                        ==> inp m t IN tr_tensor_diagonal_available
                              (S UNION
                               IMAGE (\j x. G j (\t. if t < N j then inp j t x else F))
                                     {j | j < m})) /\
           (!d. d IN D
                ==> ?e. e IN tr_tensor_diagonal_available
                              (S UNION
                               IMAGE (\j x. G j (\t. if t < N j then inp j t x else F))
                                     {j | j < L}) /\
                        !x. x IN U ==> d x = e x)`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_DSL_LIFT_TRACE);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_REF_CLAUSES = prove
 (`!(Ix:B->bool) k.
     (!d. INL d IN tr_tensor_diagonal_wire_plan_ref Ix k) /\
     (!i. INR (INL i) IN tr_tensor_diagonal_wire_plan_ref Ix k <=> i IN Ix) /\
     (!l. INR (INR l) IN tr_tensor_diagonal_wire_plan_ref Ix k <=> l < k)`,
  REWRITE_TAC[tr_tensor_diagonal_wire_plan_ref; IN_UNION; IN_IMAGE; IN_UNIV; IN_ELIM_THM;
              sum_DISTINCT; sum_INJECTIVE] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_READ_REFS = prove
 (`!(u:B->bool) f g (Ix:B->bool) m r.
     r IN IMAGE INL (:bool) UNION IMAGE (\i. INR (INL i)) Ix UNION
          IMAGE (\l. INR (INR l)) {l | l < m} /\
     (!l. l < m ==> f l = g l)
     ==> tr_tensor_diagonal_wire_plan_read u f r = tr_tensor_diagonal_wire_plan_read u g r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_wire_plan_read;
    tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_REFS_MONO = prove
 (`!(Ix:B->bool) m k r.
     m <= k /\
     r IN IMAGE INL (:bool) UNION IMAGE (\i. INR (INL i)) Ix UNION
          IMAGE (\l. INR (INR l)) {l | l < m}
     ==> r IN tr_tensor_diagonal_wire_plan_ref Ix k`,
  REWRITE_TAC[tr_tensor_diagonal_wire_plan_ref; IN_UNION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
  MESON_TAC[LTE_TRANS]);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_RESTRICT_LT = prove
 (`!k (f:num->Z) i. i < k ==> RESTRICTION {i | i < k} f i = f i`,
  SIMP_TAC[RESTRICTION; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_MAKES_REALIZE_FROM = prove
 (`!w (U:A->bool) S k D (Ix:B->bool) (x:A->B->bool) (Jx:J->bool) y.
     tr_tensor_diagonal_makes w U S k D /\
     (!b. b IN S ==> ?i. i IN Ix /\ !s. s IN U ==> b s = x s i) /\
     (!j. j IN Jx ==> ?d. d IN D /\ !s. s IN U ==> d s = y s j)
     ==> ?P. tr_tensor_diagonal_wire_plan Ix Jx w k P /\
             !s j. s IN U /\ j IN Jx ==> tr_tensor_diagonal_wire_plan_eval P (x s) j = y s j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Sx") (LABEL_TAC "Dy"))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_REALIZE_TRACE) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num` (X_CHOOSE_THEN `N:num->num`
    (X_CHOOSE_THEN `inp:num->num->A->bool` (X_CHOOSE_THEN `G:num->(num->bool)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "lk")
        (CONJUNCTS_THEN2 (LABEL_TAC "gates") (LABEL_TAC "out"))))))) THEN
  ABBREV_TAC `V = \j x. (G:num->(num->bool)->bool) j
                         (\t. if t < (N:num->num) j then (inp:num->num->A->bool) j t x else F)` THEN
  SUBGOAL_THEN
   `!j x. (G:num->(num->bool)->bool) j
            (\t. if t < (N:num->num) j then (inp:num->num->A->bool) j t x else F) <=>
          (V:num->A->bool) j x`
  (LABEL_TAC "V") THENL [EXPAND_TAC "V" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m e. e IN tr_tensor_diagonal_available
                 ((S:(A->bool)->bool) UNION IMAGE (V:num->A->bool) {j | j < m})
          ==> ?r. r IN tr_tensor_diagonal_wire_plan_ref (Ix:B->bool) m /\
                  !s. s IN U
                      ==> tr_tensor_diagonal_wire_plan_read ((x:A->B->bool) s) (\l. V l s) r = e s`
  (LABEL_TAC "avref") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN2 MP_TAC (X_CHOOSE_THEN `b:bool` SUBST1_TAC) o
      REWRITE_RULE[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES]) THENL
     [REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(DISJ_CASES_THEN2 (fun th -> USE_THEN "Sx" (MP_TAC o C MATCH_MP th))
         (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
       [DISCH_THEN(X_CHOOSE_THEN `i:B` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `INR (INL (i:B)):bool+(B+num)`;
        EXISTS_TAC `INR (INR (j:num)):bool+(B+num)`];
      EXISTS_TAC `INL (b:bool):bool+(B+num)`] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_REF_CLAUSES; tr_tensor_diagonal_wire_plan_read;
                 tr_tensor_diagonal_sum_elim];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ar:num->num->bool+(B+num).
      !m t. m < L /\ t < (N:num->num) m
            ==> ar m t IN tr_tensor_diagonal_wire_plan_ref (Ix:B->bool) m /\
                !s. s IN U
                    ==> tr_tensor_diagonal_wire_plan_read ((x:A->B->bool) s)
                          (\l. (V:num->A->bool) l s) (ar m t) = (inp:num->num->A->bool) m t s`
  (X_CHOOSE_THEN `ar:num->num->bool+(B+num)` (LABEL_TAC "ar")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?ou:J->bool+(B+num).
      !j. j IN Jx
          ==> ou j IN tr_tensor_diagonal_wire_plan_ref (Ix:B->bool) L /\
              !s. s IN U
                  ==> tr_tensor_diagonal_wire_plan_read ((x:A->B->bool) s)
                        (\l. (V:num->A->bool) l s) (ou j) = (y:A->J->bool) s j`
  (X_CHOOSE_THEN `ou:J->bool+(B+num)` (LABEL_TAC "ou")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:J` THEN
    ASM_CASES_TAC `(j:J) IN Jx` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "Dy" (MP_TAC o C MATCH_MP (ASSUME `(j:J) IN Jx`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "out" (MP_TAC o C MATCH_MP (ASSUME `(d:A->bool) IN D`)) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `arg = \i j. if i < L /\ j < (N:num->num) i
                then (ar:num->num->bool+(B+num)) i j else INL F` THEN
  ABBREV_TAC
   `op = \i (v:num->bool). if i < L
                           then (G:num->(num->bool)->bool) i
                                  (\t. if t < (N:num->num) i then v t else F)
                           else F` THEN
  SUBGOAL_THEN
   `!i j. (arg:num->num->bool+(B+num)) i j IN tr_tensor_diagonal_wire_plan_ref (Ix:B->bool) i`
  (LABEL_TAC "argref") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "arg" THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_REF_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u i f g.
      (!l. l < i ==> (f l <=> g l))
      ==> (op:num->(num->bool)->bool) i
            (\j. if j < MAX 4 w
                 then tr_tensor_diagonal_wire_plan_read (u:B->bool) f
                        ((arg:num->num->bool+(B+num)) i j)
                 else F) =
          op i (\j. if j < MAX 4 w then tr_tensor_diagonal_wire_plan_read u g (arg i j) else F)`
  (LABEL_TAC "cong") THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_REALIZE_READ_REFS THEN
    MAP_EVERY EXISTS_TAC [`Ix:B->bool`; `i:num`] THEN
    ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_wire_plan_ref];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?TR:(B->bool)->num->bool.
      !u i. TR u i = (op:num->(num->bool)->bool) i
                       (\j. if j < MAX 4 w
                            then tr_tensor_diagonal_wire_plan_read u (TR u)
                                   ((arg:num->num->bool+(B+num)) i j)
                            else F)`
  (X_CHOOSE_THEN `TR:(B->bool)->num->bool` (LABEL_TAC "TR")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `u:B->bool` THEN
    MATCH_MP_TAC(MATCH_MP WF_REC WF_num) THEN USE_THEN "cong" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s l. s IN U /\ l < L
          ==> ((TR:(B->bool)->num->bool) ((x:A->B->bool) s) l <=> (V:num->A->bool) l s)`
  (LABEL_TAC "sem") THENL
   [GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `l:num` THEN INTRO_TAC "ih; su ll" THEN
    USE_THEN "TR" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    TRANS_TAC EQ_TRANS
     `(op:num->(num->bool)->bool) l
        (\j. if j < MAX 4 w
             then tr_tensor_diagonal_wire_plan_read ((x:A->B->bool) s) (\l. (V:num->A->bool) l s)
                    ((arg:num->num->bool+(B+num)) l j)
             else F)` THEN
    CONJ_TAC THENL
     [USE_THEN "cong" MATCH_MP_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "op" THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "V" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_wire_plan (arg:num->num->bool+(B+num))
                (op:num->(num->bool)->bool) (ou:J->bool+(B+num))
                (\u. RESTRICTION {i | i < k} ((TR:(B->bool)->num->bool) u))` THEN
  REWRITE_TAC[tr_tensor_diagonal_wire_plan; tr_tensor_diagonal_wire_plan_eval;
              tr_tensor_diagonal_wire_plan_arg; tr_tensor_diagonal_wire_plan_op;
              tr_tensor_diagonal_wire_plan_out; tr_tensor_diagonal_wire_plan_trace;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_REALIZE_REFS_MONO THEN
    EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[LT_IMP_LE; GSYM tr_tensor_diagonal_wire_plan_ref];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_REFS_MONO; tr_tensor_diagonal_wire_plan_ref];
    MAP_EVERY X_GEN_TAC [`u:B->bool`; `tt:num->bool`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; RESTRICTION_UNIQUE_ALT; IN_ELIM_THM]) THEN
    EQ_TAC THEN DISCH_THEN(LABEL_TAC "h") THENL [ALL_TAC; MATCH_MP_TAC num_WF] THEN
    X_GEN_TAC `i:num` THENL [INTRO_TAC "i"; INTRO_TAC "ih; i"] THEN HYP SIMP_TAC "h i" [] THENL
     [USE_THEN "TR" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]);
      USE_THEN "TR" (fun th -> GEN_REWRITE_TAC RAND_CONV [th])] THEN
    USE_THEN "cong" MATCH_MP_TAC THENL
     [HYP MESON_TAC "h i" [LT_TRANS]; HYP MESON_TAC "ih i" [LT_TRANS]];
    INTRO_TAC "!s j; s j" THEN REMOVE_THEN "ou" (MP_TAC o SPEC `j:J`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> ASM_SIMP_TAC[GSYM th])) THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_REALIZE_READ_REFS THEN
    MAP_EVERY EXISTS_TAC [`Ix:B->bool`; `L:num`] THEN
    ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_wire_plan_ref] THEN
    HYP MESON_TAC "sem s lk" [TR_TENSOR_DIAGONAL_DSL_REALIZE_RESTRICT_LT; LTE_TRANS]]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_REALIZE = prove
 (`!(c:diagonal_codec) w k l m (Jx:J->bool) y.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k /\
     tr_tensor_diagonal_makes w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) l (IMAGE (\j a. y a j) Jx) /\
     k + l <= m
     ==> ?P. tr_tensor_diagonal_wire_plan (tr_tensor_diagonal_codec_idx c) (NONE INSERT IMAGE SOME Jx) w m P /\
             (!u. tr_tensor_diagonal_wire_plan_eval P u NONE <=> u IN tr_tensor_diagonal_codec_range c) /\
             (!a j. a IN tr_tensor_diagonal_codec_dom c /\ j IN Jx
                    ==> tr_tensor_diagonal_wire_plan_eval P (tr_tensor_diagonal_codec_val c a) (SOME j) = y a j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_fast] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `tr_tensor_diagonal_codec_dom (c:diagonal_codec)`;
                 `(:B->bool)`; `tr_tensor_diagonal_codec_src (c:diagonal_codec)`; `l:num`;
                 `IMAGE (\j:J a:A. (y:A->J->bool) a j) Jx`;
                 `tr_tensor_diagonal_codec_val (c:diagonal_codec)`;
                 `tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx (c:diagonal_codec))`]
         TR_TENSOR_DIAGONAL_MAKES_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_codec_src; tr_tensor_diagonal_codec_of_fn;
      FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN EXISTS_TAC `\u:B->bool. u i` THEN
    REWRITE_TAC[tr_tensor_diagonal_coords; IN_IMAGE] THEN EXISTS_TAC `i:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:((B->bool)->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E"))) THEN
  SUBGOAL_THEN
   `?ee:J->(B->bool)->bool.
      !j. j IN Jx ==> ee j IN E /\
                      !a. a IN tr_tensor_diagonal_codec_dom c
                          ==> (y:A->J->bool) a j =
                              ee j (tr_tensor_diagonal_codec_val (c:diagonal_codec) a)`
  (X_CHOOSE_THEN `ee:J->(B->bool)->bool` (LABEL_TAC "ee")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:J` THEN
    ASM_CASES_TAC `(j:J) IN Jx` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`w:num`; `(:B->bool)`;
                 `tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx (c:diagonal_codec))`; `m:num`;
                 `{\u:B->bool. u IN tr_tensor_diagonal_codec_range (c:diagonal_codec)}
                  UNION (E:((B->bool)->bool)->bool)`;
                 `tr_tensor_diagonal_codec_idx (c:diagonal_codec)`;
                 `\u:B->bool. u`; `NONE INSERT IMAGE SOME (Jx:J->bool)`;
                 `\u:B->bool jo:J option. tr_tensor_diagonal_option_elim
                    (u IN tr_tensor_diagonal_codec_range (c:diagonal_codec))
                    (\j. (ee:J->(B->bool)->bool) j u) jo`]
         TR_TENSOR_DIAGONAL_MAKES_REALIZE_FROM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_MONO THEN EXISTS_TAC `k + l:num` THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_UNION; tr_tensor_diagonal_bit];
      REWRITE_TAC[tr_tensor_diagonal_coords; FORALL_IN_IMAGE; IN_UNIV] THEN
      X_GEN_TAC `i:B` THEN DISCH_TAC THEN EXISTS_TAC `i:B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; tr_tensor_diagonal_option_elim; IN_UNIV] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `\u:B->bool. u IN tr_tensor_diagonal_codec_range (c:diagonal_codec)` THEN
        REWRITE_TAC[IN_UNION; IN_SING];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_option_elim;
    IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Realization looms.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_realization_loom_INDUCT,tr_tensor_diagonal_realization_loom_RECURSION = define_type
 "tr_tensor_diagonal_realization_loom =
    tr_tensor_diagonal_mk_realization_loom (W->bool)
                                           (num->num->bool->W->bool)
                                           (W->bool) (W->int)
                                           (A->num->bool) (A->num->W)";;

let tr_tensor_diagonal_realization_loom_word = define
 `tr_tensor_diagonal_realization_loom_word
    (tr_tensor_diagonal_mk_realization_loom (ws:W->bool) ok bt sc (rw:A->num->bool) col) = ws`;;

let tr_tensor_diagonal_realization_loom_ok = define
 `tr_tensor_diagonal_realization_loom_ok
    (tr_tensor_diagonal_mk_realization_loom (ws:W->bool) ok bt sc (rw:A->num->bool) col) = ok`;;

let tr_tensor_diagonal_realization_loom_bit = define
 `tr_tensor_diagonal_realization_loom_bit
    (tr_tensor_diagonal_mk_realization_loom (ws:W->bool) ok bt sc (rw:A->num->bool) col) = bt`;;

let tr_tensor_diagonal_realization_loom_score = define
 `tr_tensor_diagonal_realization_loom_score
    (tr_tensor_diagonal_mk_realization_loom (ws:W->bool) ok bt sc (rw:A->num->bool) col) = sc`;;

let tr_tensor_diagonal_realization_loom_row = define
 `tr_tensor_diagonal_realization_loom_row
    (tr_tensor_diagonal_mk_realization_loom (ws:W->bool) ok bt sc (rw:A->num->bool) col) = rw`;;

let tr_tensor_diagonal_realization_loom_col = define
 `tr_tensor_diagonal_realization_loom_col
    (tr_tensor_diagonal_mk_realization_loom (ws:W->bool) ok bt sc (rw:A->num->bool) col) = col`;;

let tr_tensor_diagonal_realization_loom = new_definition
 `tr_tensor_diagonal_realization_loom (X:A->bool) b lab (wt:A->int) n m
                      (L:(A,W)tr_tensor_diagonal_realization_loom) <=>
    b <= m + 1 /\
    FINITE (tr_tensor_diagonal_realization_loom_word L) /\
    (!v. v IN tr_tensor_diagonal_realization_loom_word L
         ==> abs (tr_tensor_diagonal_realization_loom_score L v) <= &1) /\
    (!a. a IN X ==> EXTENSIONAL {i | i < n + 1} (tr_tensor_diagonal_realization_loom_row L a) /\
                    EXTENSIONAL {j | j < m + 1} (tr_tensor_diagonal_realization_loom_col L a) /\
                    !j. j < m + 1
                        ==> tr_tensor_diagonal_realization_loom_col L a j IN
                            tr_tensor_diagonal_realization_loom_word L) /\
    (!a a'. a IN X /\ a' IN X /\
            tr_tensor_diagonal_realization_loom_row L a = tr_tensor_diagonal_realization_loom_row L a'
            ==> a = a') /\
    (!a i j. a IN X /\ i < n + 1 /\ j < m + 1
             ==> tr_tensor_diagonal_realization_loom_ok L i j (tr_tensor_diagonal_realization_loom_row L a i)
                                              (tr_tensor_diagonal_realization_loom_col L a j)) /\
    (!u v. EXTENSIONAL {i | i < n + 1} u /\ EXTENSIONAL {j | j < m + 1} v /\
           (!j. j < m + 1 ==> v j IN tr_tensor_diagonal_realization_loom_word L) /\
           (!i j. i < n + 1 /\ j < m + 1 ==> tr_tensor_diagonal_realization_loom_ok L i j (u i) (v j))
           ==> ?a. a IN X /\ tr_tensor_diagonal_realization_loom_row L a = u /\
                   tr_tensor_diagonal_realization_loom_col L a = v) /\
    (!a j. a IN X /\ j < m + 1
           ==> tr_tensor_diagonal_realization_loom_score L (tr_tensor_diagonal_realization_loom_col L a j) = wt a) /\
    (!a j. a IN X /\ j < b
           ==> (tr_tensor_diagonal_realization_loom_bit L (tr_tensor_diagonal_realization_loom_col L a j) <=>
                lab a j))`;;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_BIN = prove
 (`!u L. nsum {i | i < L} (\i. if u i then 2 EXP i else 0) < 2 EXP L /\
         !j. tr_tensor_diagonal_nat_testbit (nsum {i | i < L} (\i. if u i then 2 EXP i else 0)) j <=>
             j < L /\ u j`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_DSL_ARITH_BIN);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_BIN_ID = prove
 (`!v L. v < 2 EXP L
         ==> nsum {s | s < L} (\s. if tr_tensor_diagonal_nat_testbit v s then 2 EXP s else 0) = v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_NAT_BITS_EQ THEN
  X_GEN_TAC `s:num` THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_BIN] THEN
  ASM_CASES_TAC `s < L` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_LT THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `2 EXP L` THEN ASM_REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_READ_INPUTS = prove
 (`!(u:B->bool) u' t Ix k r.
     r IN tr_tensor_diagonal_wire_plan_ref Ix k /\ (!i. i IN Ix ==> u i = u' i)
     ==> tr_tensor_diagonal_wire_plan_read u t r = tr_tensor_diagonal_wire_plan_read u' t r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_wire_plan_ref; IN_UNION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_wire_plan_read;
    tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_PLAN_TRACE_EQ = prove
 (`!(Ix:B->bool) (Jx:J->bool) w k P.
     tr_tensor_diagonal_wire_plan Ix Jx w k P
     ==> !u i. i < k
               ==> tr_tensor_diagonal_wire_plan_trace P u i =
                   tr_tensor_diagonal_wire_plan_op P i
                     (\j. if j < MAX 4 w
                          then tr_tensor_diagonal_wire_plan_read u (tr_tensor_diagonal_wire_plan_trace P u)
                                 (tr_tensor_diagonal_wire_plan_arg P i j)
                          else F)`,
  ASM_SMT_TAC[tr_tensor_diagonal_wire_plan]);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_PLAN_INPUTS = prove
 (`!(Ix:B->bool) (Jx:J->bool) w k P u u'.
     tr_tensor_diagonal_wire_plan Ix Jx w k P /\ (!i. i IN Ix ==> u i = u' i)
     ==> tr_tensor_diagonal_wire_plan_trace P u = tr_tensor_diagonal_wire_plan_trace P u'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_REALIZE_PLAN_TRACE_EQ) THEN
  DISCH_THEN(LABEL_TAC "eq") THEN
  UNDISCH_TAC `tr_tensor_diagonal_wire_plan (Ix:B->bool) (Jx:J->bool) w k P` THEN
  REWRITE_TAC[tr_tensor_diagonal_wire_plan] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "args")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ext") (LABEL_TAC "iff")))) THEN
  USE_THEN "iff" (MP_TAC o SPECL [`u':B->bool`; `tr_tensor_diagonal_wire_plan_trace (P:(B,J)tr_tensor_diagonal_wire_plan) u`]) THEN
  USE_THEN "ext" (fun th -> REWRITE_TAC[th]) THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "eq" (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP th (ASSUME `i < k`)]) THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_READ_INPUTS]);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_REF_SIZE = prove
 (`!(Ix:B->bool) K.
     FINITE Ix ==> tr_tensor_diagonal_wire_plan_ref Ix K HAS_SIZE (2 + CARD Ix + K)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_wire_plan_ref; HAS_SIZE] THEN
  SUBGOAL_THEN
   `FINITE (IMAGE INL (:bool):(bool+(B+num))->bool) /\
    FINITE (IMAGE (\i:B. INR (INL i):bool+(B+num)) Ix) /\
    FINITE (IMAGE (\l. INR (INR l):bool+(B+num)) {l:num | l < K})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FINITE_BOOL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[CARD_IMAGE_INJ; FINITE_BOOL; CARD_BOOL; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_DSL_REALIZE_SCORE = prove
 (`!z:int. abs z <= &1
           ==> (if tr_tensor_diagonal_int_testbit z 1 then -- &1
                else if tr_tensor_diagonal_int_testbit z 0 then &1 else &0) = z`,
  ASM_SMT_TAC[tr_tensor_diagonal_int_testbit]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_LOOM = prove
 (`!(c:diagonal_codec) w k b m lab wt.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word {j:num | j < b}) w (tr_tensor_diagonal_codec_dom c)
                   (tr_tensor_diagonal_codec_src c) k lab /\
     tr_tensor_diagonal_digits w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) k wt /\
     (!a. a IN tr_tensor_diagonal_codec_dom c ==> abs (wt a) <= &1) /\
     b <= m + 1 /\ k + (2 + b) * k <= m + 1
     ==> ?L:(A,num)tr_tensor_diagonal_realization_loom.
           tr_tensor_diagonal_realization_loom (tr_tensor_diagonal_codec_dom c) b lab wt
                               (2 + tr_tensor_diagonal_codec_len c + m) m L /\
           CARD (tr_tensor_diagonal_realization_loom_word L) <= 2 EXP (MAX 4 w + 5)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "codec") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "lab") (CONJUNCTS_THEN2 (LABEL_TAC "wt")
      (CONJUNCTS_THEN2 (LABEL_TAC "wt1") (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_codec_idx (c:diagonal_codec))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_codec]; ALL_TAC] THEN
  ABBREV_TAC `Jx = IMAGE INL {i:num | i < 2} UNION IMAGE INR {j:num | j < b}` THEN
  SUBGOAL_THEN
   `(Jx:(num+num)->bool) HAS_SIZE (2 + b) /\
    (!i. INL i IN Jx <=> i < 2) /\ (!j. INR j IN Jx <=> j < b)`
  (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM) o REWRITE_RULE[HAS_SIZE])
     (LABEL_TAC "jx")) THENL
   [EXPAND_TAC "Jx" THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_SIZE_UNION THEN
      SIMP_TAC[HAS_SIZE_IMAGE_INJ; HAS_SIZE_NUMSEG_LT; sum_INJECTIVE] THEN SET_TAC[sum_DISTINCT];
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; sum_DISTINCT; sum_INJECTIVE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `w:num`; `k:num`; `(2 + b) * k`; `m + 1`; `Jx:(num+num)->bool`;
                 `\a:A. tr_tensor_diagonal_sum_elim
                          (\i. tr_tensor_diagonal_int_testbit ((wt:A->int) a) i)
                          ((lab:A->num->bool) a)`]
         TR_TENSOR_DIAGONAL_CODEC_FAST_REALIZE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_RANGE THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Jx" THEN
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; tr_tensor_diagonal_sum_elim] THEN
    USE_THEN "lab" MP_TAC THEN USE_THEN "wt" MP_TAC THEN
    SIMP_TAC[tr_tensor_diagonal_digits; tr_tensor_diagonal_codec_easy;
             tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(B,(num+num) option)tr_tensor_diagonal_wire_plan`
    (CONJUNCTS_THEN2 (LABEL_TAC "plan")
      (CONJUNCTS_THEN2 (LABEL_TAC "none") (LABEL_TAC "some")))) THEN
  USE_THEN "plan" (LABEL_TAC "teq" o MATCH_MP TR_TENSOR_DIAGONAL_DSL_REALIZE_PLAN_TRACE_EQ) THEN
  USE_THEN "plan" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_wire_plan]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "args")
    (CONJUNCTS_THEN2 (LABEL_TAC "outs") (CONJUNCTS_THEN2 (LABEL_TAC "ext")
      (LABEL_TAC "iff")))) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_idx (c:diagonal_codec)`; `m + 1`]
    TR_TENSOR_DIAGONAL_DSL_REALIZE_REF_SIZE) THEN
  ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_codec_len;
                  ARITH_RULE `2 + l + m + 1 = (2 + l + m) + 1`] THEN
  ABBREV_TAC `N = (2 + tr_tensor_diagonal_codec_len (c:diagonal_codec) + m) + 1` THEN
  SUBGOAL_THEN `0 < N` (LABEL_TAC "n0") THENL [EXPAND_TAC "N" THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->bool+(B+num)` (CONJUNCTS_THEN2 (LABEL_TAC "ein")
     (MP_TAC o REWRITE_RULE[EXISTS_UNIQUE_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM; FORALL_AND_THM;
                            TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`])) o
    MATCH_MP HAS_SIZE_INDEX) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `einv:bool+(B+num)->num` (LABEL_TAC "einvp"))
    (LABEL_TAC "euniq")) THEN
  SUBGOAL_THEN `!i. i < N ==> (einv:bool+(B+num)->num) ((e:num->bool+(B+num)) i) = i`
  (LABEL_TAC "einve") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `qry = \j s. if s = 0
                then tr_tensor_diagonal_wire_plan_out
                       (P:(B,(num+num) option)tr_tensor_diagonal_wire_plan) NONE
                else if s = 1 then tr_tensor_diagonal_wire_plan_out P (SOME (INL 0))
                else if s = 2 then tr_tensor_diagonal_wire_plan_out P (SOME (INL 1))
                else if s = 3
                     then (if j < b then tr_tensor_diagonal_wire_plan_out P (SOME (INR j))
                           else INL F)
                else if s = 4 then INR (INR j)
                else tr_tensor_diagonal_wire_plan_arg P j (s - 5)` THEN
  SUBGOAL_THEN
   `!j s. j < m + 1 /\ s < MAX 4 w + 5
          ==> (qry:num->num->bool+(B+num)) j s IN
              tr_tensor_diagonal_wire_plan_ref
                (tr_tensor_diagonal_codec_idx (c:diagonal_codec)) (m + 1)` (LABEL_TAC "qref") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "qry" THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_REF_CLAUSES]) THEN
    ((USE_THEN "outs" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE; option_INJ; UNWIND_THM1; ARITH]) ORELSE
     (USE_THEN "args" MATCH_MP_TAC THEN ASM_ARITH_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (qry:num->num->bool+(B+num)) j 0 =
        tr_tensor_diagonal_wire_plan_out
          (P:(B,(num+num) option)tr_tensor_diagonal_wire_plan) NONE /\
        qry j 1 = tr_tensor_diagonal_wire_plan_out P (SOME (INL 0)) /\
        qry j 2 = tr_tensor_diagonal_wire_plan_out P (SOME (INL 1)) /\
        qry j 3 = (if j < b then tr_tensor_diagonal_wire_plan_out P (SOME (INR j)) else INL F) /\
        qry j 4 = INR (INR j) /\
        !t. qry j (5 + t) = tr_tensor_diagonal_wire_plan_arg P j t`
  (LABEL_TAC "qv") THENL
   [EXPAND_TAC "qry" THEN
    REWRITE_TAC[ARITH; ADD_SUB2; ARITH_RULE `~(5 + t = 0) /\ ~(5 + t = 1) /\ ~(5 + t = 2) /\
                                             ~(5 + t = 3) /\ ~(5 + t = 4)`];
    ALL_TAC] THEN
  ABBREV_TAC `code = \f:num->bool. nsum {s | s < MAX 4 w + 5}
                                        (\s. if f s then 2 EXP s else 0)` THEN
  SUBGOAL_THEN
   `(!f. (code:(num->bool)->num) f < 2 EXP (MAX 4 w + 5)) /\
    (!f s. s < MAX 4 w + 5 ==> tr_tensor_diagonal_nat_testbit (code f) s = f s) /\
    (!v. v < 2 EXP (MAX 4 w + 5) ==> code (\s. tr_tensor_diagonal_nat_testbit v s) = v) /\
    (!f g. (!s. s < MAX 4 w + 5 ==> f s = g s) ==> code f = code g)`
  (CONJUNCTS_THEN2 (LABEL_TAC "cbound") (CONJUNCTS_THEN2 (LABEL_TAC "cbits")
     (CONJUNCTS_THEN2 (LABEL_TAC "cid") (LABEL_TAC "cext")))) THENL
   [EXPAND_TAC "code" THEN SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_BIN;
      TR_TENSOR_DIAGONAL_DSL_REALIZE_BIN_ID] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  LABEL_TAC "ar" (ARITH_RULE
   `0 < MAX 4 w + 5 /\ 1 < MAX 4 w + 5 /\ 2 < MAX 4 w + 5 /\ 3 < MAX 4 w + 5 /\ 4 < MAX 4 w + 5 /\
    (!t. 5 + t < MAX 4 w + 5 <=> t < MAX 4 w) /\ 0 < m + 1`) THEN
  ABBREV_TAC
   `rd = \u:B->bool r. tr_tensor_diagonal_wire_plan_read u
           (tr_tensor_diagonal_wire_plan_trace
              (P:(B,(num+num) option)tr_tensor_diagonal_wire_plan) u) r` THEN
  SUBGOAL_THEN
   `(!u d. (rd:(B->bool)->bool+(B+num)->bool) u (INL d) = d) /\ (!u i. rd u (INR (INL i)) = u i) /\
    (!u jj. rd u (tr_tensor_diagonal_wire_plan_out
                    (P:(B,(num+num) option)tr_tensor_diagonal_wire_plan) jj) =
            tr_tensor_diagonal_wire_plan_eval P u jj) /\
    (!u j. j < m + 1
           ==> (rd u (INR (INR j)) <=>
                tr_tensor_diagonal_wire_plan_op P j
                  (\t. if t < MAX 4 w then rd u (tr_tensor_diagonal_wire_plan_arg P j t) else F)))`
  (LABEL_TAC "rdf") THENL
   [EXPAND_TAC "rd" THEN
    HYP SIMP_TAC "teq" [tr_tensor_diagonal_wire_plan_read; tr_tensor_diagonal_sum_elim;
                        tr_tensor_diagonal_wire_plan_eval];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN tr_tensor_diagonal_codec_dom c
        ==> tr_tensor_diagonal_codec_val (c:diagonal_codec) a IN
            tr_tensor_diagonal_codec_range c`
  (LABEL_TAC "valr") THENL
   [REWRITE_TAC[tr_tensor_diagonal_codec_range; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `tr_tensor_diagonal_mk_realization_loom {v:num | v < 2 EXP (MAX 4 w + 5)}
     (\i j h v. (!d. (e:num->bool+(B+num)) i = INL d ==> h = d) /\
                (!s. s < MAX 4 w + 5 /\ e i = (qry:num->num->bool+(B+num)) j s
                     ==> h = tr_tensor_diagonal_nat_testbit v s) /\
                tr_tensor_diagonal_nat_testbit v 0 /\
                (tr_tensor_diagonal_nat_testbit v 4 <=>
                 tr_tensor_diagonal_wire_plan_op
                   (P:(B,(num+num) option)tr_tensor_diagonal_wire_plan) j
                   (\t. if t < MAX 4 w then tr_tensor_diagonal_nat_testbit v (5 + t) else F)))
     (\v. tr_tensor_diagonal_nat_testbit v 3)
     (\v. if tr_tensor_diagonal_nat_testbit v 2 then -- &1
          else if tr_tensor_diagonal_nat_testbit v 1 then &1 else &0)
     (\a. RESTRICTION {i | i < N}
            (\i. (rd:(B->bool)->bool+(B+num)->bool)
                   (tr_tensor_diagonal_codec_val (c:diagonal_codec) a) (e i)))
     (\a. RESTRICTION {j | j < m + 1}
            (\j. (code:(num->bool)->num)
                   (\s. rd (tr_tensor_diagonal_codec_val c a)
                           ((qry:num->num->bool+(B+num)) j s))))` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_realization_loom; tr_tensor_diagonal_realization_loom_word;
    tr_tensor_diagonal_realization_loom_ok; tr_tensor_diagonal_realization_loom_bit;
    tr_tensor_diagonal_realization_loom_score; tr_tensor_diagonal_realization_loom_row;
    tr_tensor_diagonal_realization_loom_col; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL;
    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN INT_ARITH_TAC;
    HYP SIMP_TAC "cbound" [TR_TENSOR_DIAGONAL_DSL_REALIZE_RESTRICT_LT];
    INTRO_TAC "!a a'; a1 a2 eq" THEN
    USE_THEN "codec" (MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_codec]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `bb:B` THEN DISCH_TAC THEN
    REMOVE_THEN "eq" (MP_TAC o SPEC `(einv:bool+(B+num)->num) (INR (INL (bb:B)))`) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_REF_CLAUSES];
    INTRO_TAC "!a i j; a i j" THEN
    HYP SIMP_TAC "a i j cbits ar qv rdf none valr" [TR_TENSOR_DIAGONAL_DSL_REALIZE_RESTRICT_LT];
    INTRO_TAC "!u v; uext vext vw okall" THEN
    ABBREV_TAC `uu = \bb:B. (u:num->bool) ((einv:bool+(B+num)->num) (INR (INL bb)))` THEN
    ABBREV_TAC `tt = RESTRICTION {l | l < m + 1}
                       (\l. (u:num->bool) ((einv:bool+(B+num)->num) (INR (INR l))))` THEN
    SUBGOAL_THEN
     `!r. r IN tr_tensor_diagonal_wire_plan_ref
                 (tr_tensor_diagonal_codec_idx (c:diagonal_codec)) (m + 1)
          ==> (tr_tensor_diagonal_wire_plan_read (uu:B->bool) (tt:num->bool) r <=>
               (u:num->bool) ((einv:bool+(B+num)->num) r))`
    (LABEL_TAC "A") THENL
     [GEN_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_wire_plan_ref; IN_UNION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
      DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `d:bool` SUBST1_TAC)
        (DISJ_CASES_THEN2 (X_CHOOSE_THEN `bb:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
                          (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
      REWRITE_TAC[tr_tensor_diagonal_wire_plan_read; tr_tensor_diagonal_sum_elim] THENL
       [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_REF_CLAUSES];
        EXPAND_TAC "uu" THEN REWRITE_TAC[];
        EXPAND_TAC "tt" THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j s. j < m + 1 /\ s < MAX 4 w + 5
            ==> (tr_tensor_diagonal_wire_plan_read (uu:B->bool) (tt:num->bool)
                   ((qry:num->num->bool+(B+num)) j s) <=>
                 tr_tensor_diagonal_nat_testbit ((v:num->num) j) s)`
    (LABEL_TAC "B") THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(tt:num->bool) =
      tr_tensor_diagonal_wire_plan_trace (P:(B,(num+num) option)tr_tensor_diagonal_wire_plan) uu`
    (LABEL_TAC "C") THENL
     [USE_THEN "iff" (MP_TAC o SPECL [`uu:B->bool`; `tt:num->bool`]) THEN
      ANTS_TAC THENL
       [EXPAND_TAC "tt" THEN REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "j") THEN
      USE_THEN "okall" (MP_TAC o SPECL [`0`; `j:num`]) THEN
      USE_THEN "B" (fun th -> HYP SIMP_TAC "j ar qv n0"
        [tr_tensor_diagonal_wire_plan_read; tr_tensor_diagonal_sum_elim; GSYM th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(uu:B->bool) IN tr_tensor_diagonal_codec_range (c:diagonal_codec)` MP_TAC THENL
     [USE_THEN "none" (fun th -> REWRITE_TAC[GSYM th; tr_tensor_diagonal_wire_plan_eval]) THEN
      USE_THEN "C" (SUBST1_TAC o SYM) THEN USE_THEN "okall" (MP_TAC o SPECL [`0`; `0`]) THEN
      USE_THEN "B" (fun th -> HYP SIMP_TAC "ar qv n0" [GSYM th]);
      ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_codec_range; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "au"))) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[RESTRICTION_UNIQUE; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!r. r IN tr_tensor_diagonal_wire_plan_ref
                 (tr_tensor_diagonal_codec_idx (c:diagonal_codec)) (m + 1)
          ==> ((rd:(B->bool)->bool+(B+num)->bool) (tr_tensor_diagonal_codec_val c a) r <=>
               (u:num->bool) ((einv:bool+(B+num)->num) r))`
    (LABEL_TAC "rda") THENL
     [INTRO_TAC "!r; r" THEN EXPAND_TAC "rd" THEN
     ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_REALIZE_PLAN_INPUTS;
       TR_TENSOR_DIAGONAL_DSL_REALIZE_READ_INPUTS];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    INTRO_TAC "!a j; a j" THEN
    HYP SIMP_TAC "a j cbits ar qv rdf some jx wt1"
     [TR_TENSOR_DIAGONAL_DSL_REALIZE_RESTRICT_LT; tr_tensor_diagonal_sum_elim;
      TR_TENSOR_DIAGONAL_DSL_REALIZE_SCORE; ARITH];
    INTRO_TAC "!a j; a j" THEN
    SUBGOAL_THEN `j < m + 1` (LABEL_TAC "jm") THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    HYP SIMP_TAC "a j jm cbits ar qv rdf some jx"
     [TR_TENSOR_DIAGONAL_DSL_REALIZE_RESTRICT_LT; tr_tensor_diagonal_sum_elim]]);;
