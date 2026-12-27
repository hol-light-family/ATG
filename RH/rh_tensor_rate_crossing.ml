(* ========================================================================= *)
(* Crossing for tensor prices over an arbitrary field                        *)
(* (RH_TENSOR_RATE_CROSSING_CROSSING). For t, u > 0 and                      *)
(* |delta| < t^2 + u^2, a weighted pair of distances x y and z w is at most  *)
(* the larger of two costs of routing the two wires through relay sites p,   *)
(* p' (with weight sqrt(t^2 + u^2 + delta)) or m, m' (with weight            *)
(* sqrt(t^2 + u^2 - delta)), the second with the ends z w swapped. The       *)
(* proof uses the shifted integral crossing decomposition of the shared      *)
(* spectral books (RH_TENSOR_RATE_CROSSING_SHIFTED, proved here from the     *)
(* theorems of Tensor/tr_shared_spectral_books_energy.ml and                 *)
(* Tensor/tr_shared_spectral_books_extraction.ml) and a charge calculus      *)
(* (RH_TENSOR_RATE_CROSSING_CHARGE_..., with _CENTERED, _CUT, _CUT_REV and   *)
(* _STEP).                                                                   *)
(*                                                                           *)
(*   rh_tensor_rate_crossing_cost k P x y z w p p' t u v                     *)
(*       the cost of routing through the relay sites p, p' (weights t, u, v) *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_labels.ml): a price is          *)
(* tr_schanuel_tensor_price_is_price k P; its distance is                    *)
(* tr_schanuel_tensor_price_price_d k P; the arguments of sqrt here are      *)
(* positive. The set of the sites need not be finite: the statement          *)
(* involves eight sites only.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
needs "Tensor/tr_shared_spectral_books_extraction.ml";;
needs "Tensor/tr_shared_spectral_books_energy.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_crossing_cost = new_definition
 `rh_tensor_rate_crossing_cost (k:A ring) (P:(S)layout#(idx->A)->real)
                               (x:S) (y:S) (z:S) (w:S) (p:S) (p':S) t u v =
    t * (tr_schanuel_tensor_price_price_d k P x p +
         tr_schanuel_tensor_price_price_d k P y p') +
    u * (tr_schanuel_tensor_price_price_d k P z p +
         tr_schanuel_tensor_price_price_d k P w p') +
    v * tr_schanuel_tensor_price_price_d k P p p'`;;

let RH_TENSOR_RATE_CROSSING_CHARGE_RES = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) L t1 M U.
        tr_schanuel_tensor_price_is_price k P /\
        tr_schanuel_tensor_price_raw k (L,t1) /\ tr_schanuel_tensor_price_raw k (M,U) /\
        tr_tensor_layout_res k L t1 M U
        ==> P (tr_schanuel_tensor_price_raw_obj k (M,U)) <=
            P (tr_schanuel_tensor_price_raw_obj k (L,t1))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RES; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ]);;

let RH_TENSOR_RATE_CROSSING_CHARGE_PULL = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) L t1 M f.
        tr_schanuel_tensor_price_is_price k P /\
        tr_schanuel_tensor_price_raw k (L,t1) /\ tr_tensor_layout_local M L f
        ==> P (tr_schanuel_tensor_price_raw_obj k (M,\y. t1 (f y))) <=
            P (tr_schanuel_tensor_price_raw_obj k (L,t1))`,
  ASM_SMT_TAC[RH_TENSOR_RATE_CROSSING_CHARGE_RES; tr_schanuel_tensor_price_raw;
    TR_TENSOR_LAYOUT_LOCAL_IN; TR_TENSOR_LAYOUT_RES_PULL]);;

let RH_TENSOR_RATE_CROSSING_CHARGE_CONTRACT = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) L M V.
        tr_schanuel_tensor_price_is_price k P /\
        tr_schanuel_tensor_price_raw k (tr_tensor_layout_prod L M,V)
        ==> P (tr_schanuel_tensor_price_raw_obj k
                 (L,\x. ring_sum k (tr_tensor_layout_fmt M) (\y. V (ixpair x y)))) <=
            P (tr_schanuel_tensor_price_raw_obj k (tr_tensor_layout_prod L M,V))`,
  ASM_SMT_TAC[RH_TENSOR_RATE_CROSSING_CHARGE_RES; tr_schanuel_tensor_price_raw; RING_SUM;
    TR_TENSOR_LAYOUT_RES_CONTRACT]);;

let RH_TENSOR_RATE_CROSSING_CHARGE_MUL = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) L t1 t2.
        tr_schanuel_tensor_price_is_price k P /\
        tr_schanuel_tensor_price_raw k (L,t1) /\ tr_schanuel_tensor_price_raw k (L,t2)
        ==> P (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_mul k (t1 x) (t2 x))) <=
            P (tr_schanuel_tensor_price_raw_obj k (L,t1)) +
            P (tr_schanuel_tensor_price_raw_obj k (L,t2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(L:(S)layout,t1:idx->A)`; `(L:(S)layout,t2:idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ) THEN
  MP_TAC(ISPECL [`k:A ring`; `(L:(S)layout,t1:idx->A)`; `(L:(S)layout,t2:idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`;
                 `tr_tensor_layout_prod (L:(S)layout) L`;
                 `tr_tensor_tmul k (t1:idx->A) t2`; `L:(S)layout`; `\x:idx. ixpair x x`]
    RH_TENSOR_RATE_CROSSING_CHARGE_PULL) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD_PAIR;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

let RH_TENSOR_RATE_CROSSING_CHARGE_AT = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) L t1 a.
        tr_schanuel_tensor_price_is_price k P /\
        tr_schanuel_tensor_price_raw k (L,t1) /\ tr_tensor_layout_at L a t1
        ==> P (tr_schanuel_tensor_price_raw_obj k (L,t1)) = &0`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PURE_COST; TR_TENSOR_LAYOUT_AT_PURE;
    tr_schanuel_tensor_price_raw]);;

let RH_TENSOR_RATE_CROSSING_CHARGE_SEND = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) L Y t1 f a b.
        tr_schanuel_tensor_price_is_price k P /\ FINITE Y /\ ~(Y = {}) /\
        tr_schanuel_tensor_price_raw k
          (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y),t1) /\
        tr_tensor_layout_at L a f /\ (!x. x IN tr_tensor_layout_fmt L ==> f x IN Y)
        ==> P (tr_schanuel_tensor_price_raw_obj k (L,\x. t1 (ixpair x (f x)))) <=
            P (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y),t1)) +
            tr_schanuel_tensor_price_price_d k P a b * tr_tensor_bits Y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w' = \q. tr_tensor_wire k (ixpair ((f:idx->idx) (ixfst q)) (ixsnd q)):A` THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw k
      (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_atom (b:S) Y),(w':idx->A)) /\
    P (tr_schanuel_tensor_price_raw_obj k
         (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y),w')) <=
    tr_schanuel_tensor_price_price_d k P a b * tr_tensor_bits Y`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "w'" THEN REWRITE_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_WIRE_APPLY] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE; tr_schanuel_tensor_price_raw_edge] THEN
    EXPAND_TAC "w'" THEN
    MATCH_MP_TAC RH_TENSOR_RATE_CROSSING_CHARGE_PULL THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW; tr_schanuel_tensor_price_raw_edge;
      tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
      TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IXPROD_FST_SND; tr_tensor_layout_at];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(P:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_raw_obj k
    (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y), \x. ring_mul k ((t1:idx->A) x)
    ((w':idx->A) x)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`; `L:(S)layout`;
                   `tr_tensor_layout_atom (b:S) Y`;
                   `\x. ring_mul k ((t1:idx->A) x) ((w':idx->A) x)`]
      RH_TENSOR_RATE_CROSSING_CHARGE_CONTRACT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[tr_schanuel_tensor_price_raw; RING_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM] THEN EXPAND_TAC "w'" THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_TENSOR_WIRE_APPLY] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw]) THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA_MUL; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
                 TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_CROSSING_CHARGE_MUL]);;

let RH_TENSOR_RATE_CROSSING_CENTERED = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) L X Y R (ff:idx->idx->idx->A) i j r x y p.
        tr_schanuel_tensor_price_is_price k P /\
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\
        (!a b c. a IN X /\ b IN Y /\ c IN R ==> ff a b c IN ring_carrier k) /\
        tr_tensor_layout_at L x i /\ tr_tensor_layout_at L y j /\ tr_tensor_layout_at L p r /\
        (!a. a IN tr_tensor_layout_fmt L ==> i a IN X /\ j a IN Y /\ r a IN R)
        ==> P (tr_schanuel_tensor_price_raw_obj k (L,\a. ff (i a) (j a) (r a))) <=
            tr_schanuel_tensor_price_price_d k P x p * tr_tensor_bits X +
            tr_schanuel_tensor_price_price_d k P y p * tr_tensor_bits Y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g2 = \q. (ff:idx->idx->idx->A) (ixsnd q) (ixsnd (ixfst q)) (r (ixfst (ixfst q)))` THEN
  SUBGOAL_THEN
   `(P:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_raw_obj k
      (tr_tensor_layout_prod
        (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_atom p Y))
        (tr_tensor_layout_atom p X),(g2:idx->A))) = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_CROSSING_CHARGE_AT THEN
    EXISTS_TAC `p:S` THEN ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IXPROD_FST_SND; tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`;
                 `tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_atom p Y)`;
                 `X:idx->bool`; `g2:idx->A`; `\q. (i:idx->idx) (ixfst q)`; `x:S`; `p:S`]
    RH_TENSOR_RATE_CROSSING_CHARGE_SEND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
      TR_BASIC_IXPROD_FST_SND; tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  EXPAND_TAC "g2" THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR; REAL_ADD_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`; `L:(S)layout`;
                 `Y:idx->bool`;
                 `\q. (ff:idx->idx->idx->A) ((i:idx->idx) (ixfst q)) (ixsnd q) ((r:idx->idx) (ixfst q))`;
                 `j:idx->idx`; `y:S`; `p:S`]
    RH_TENSOR_RATE_CROSSING_CHARGE_SEND) THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_BASIC_IXPROD_FST_SND]);;

let RH_TENSOR_RATE_CROSSING_CUT = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) X Y (R:idx->bool) (fl:idx->idx->idx->A) (fr:idx->idx->idx->A) x y z w p p'.
        tr_schanuel_tensor_price_is_price k P /\
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\ FINITE R /\ ~(R = {}) /\
        (!a b c. a IN X /\ b IN Y /\ c IN R
                 ==> fl a b c IN ring_carrier k /\ fr a b c IN ring_carrier k)
        ==> P (tr_schanuel_tensor_price_raw_obj k
                (tr_tensor_layout_prod (tr_tensor_layout_wire x y X) (tr_tensor_layout_wire z w Y),
                 \q. ring_sum k R (\c. ring_mul k (fl (ixfst (ixfst q)) (ixfst (ixsnd q)) c)
                                                  (fr (ixsnd (ixfst q)) (ixsnd (ixsnd q)) c)))) <=
            rh_tensor_rate_crossing_cost k P x y z w p p'
              (tr_tensor_bits X) (tr_tensor_bits Y) (tr_tensor_bits R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_crossing_cost] THEN
  SUBGOAL_THEN
   `(!q. q IN tr_tensor_layout_fmt
           (tr_tensor_layout_prod
              (tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                                     (tr_tensor_layout_wire z w Y))
              (tr_tensor_layout_atom p R))
         ==> ixfst (ixfst (ixfst q)) IN X /\ ixsnd (ixfst (ixfst q)) IN X /\ ixsnd q IN R /\
             ixfst (ixsnd (ixfst q)) IN Y /\ ixsnd (ixsnd (ixfst q)) IN Y) /\
    (!(L:(S)layout) q.
         q IN tr_tensor_layout_fmt (tr_tensor_layout_prod L (tr_tensor_layout_atom p' R))
         ==> ixfst q IN tr_tensor_layout_fmt L /\ ixsnd q IN R)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_REL_WIRE;
     TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  ABBREV_TAC `W = tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                                        (tr_tensor_layout_wire z w Y)` THEN
  POP_ASSUM(LABEL_TAC "W") THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`;
                 `tr_tensor_layout_prod (W:(S)layout) (tr_tensor_layout_atom p R)`;
                 `X:idx->bool`; `Y:idx->bool`; `R:idx->bool`; `fl:idx->idx->idx->A`;
                 `\a:idx. ixfst (ixfst (ixfst a))`; `\a:idx. ixfst (ixsnd (ixfst a))`;
                 `\a:idx. ixsnd a`; `x:S`; `z:S`; `p:S`]
    RH_TENSOR_RATE_CROSSING_CENTERED) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`;
                 `tr_tensor_layout_prod (tr_tensor_layout_prod (W:(S)layout)
                    (tr_tensor_layout_atom p R)) (tr_tensor_layout_atom p' R)`;
                 `X:idx->bool`; `Y:idx->bool`; `R:idx->bool`; `fr:idx->idx->idx->A`;
                 `\a:idx. ixsnd (ixfst (ixfst (ixfst a)))`;
                 `\a:idx. ixsnd (ixsnd (ixfst (ixfst a)))`; `\a:idx. ixsnd a`;
                 `y:S`; `w:S`; `p':S`]
    RH_TENSOR_RATE_CROSSING_CENTERED) THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (c /\ d ==> e) ==> (a ==> c) ==> (b ==> d) ==> e`) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "W" (SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[tr_tensor_layout_at;
      tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM];
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`;
                 `tr_tensor_layout_prod (W:(S)layout) (tr_tensor_layout_atom p R)`;
                 `R:idx->bool`;
                 `\a. (fr:idx->idx->idx->A) (ixsnd (ixfst (ixfst (ixfst a))))
                        (ixsnd (ixsnd (ixfst (ixfst a)))) (ixsnd a)`;
                 `\a:idx. ixsnd a`; `p:S`; `p':S`]
    RH_TENSOR_RATE_CROSSING_CHARGE_SEND) THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw; tr_tensor_layout_at;
      TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`; `W:(S)layout`;
                 `tr_tensor_layout_atom (p:S) R`;
                 `\a. ring_mul (k:A ring)
                        ((fl:idx->idx->idx->A) (ixfst (ixfst (ixfst a)))
                           (ixfst (ixsnd (ixfst a))) (ixsnd a))
                        ((fr:idx->idx->idx->A) (ixsnd (ixfst (ixfst a)))
                           (ixsnd (ixsnd (ixfst a))) (ixsnd a))`]
    RH_TENSOR_RATE_CROSSING_CHARGE_CONTRACT) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IXPAIR; tr_schanuel_tensor_price_raw;
               RING_MUL] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_CROSSING_CHARGE_MUL; tr_schanuel_tensor_price_raw]);;

let RH_TENSOR_RATE_CROSSING_CUT_REV = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) X Y (R:idx->bool) (gl:idx->idx->idx->A)
    (gr:idx->idx->idx->A) x y z w m m'.
        tr_schanuel_tensor_price_is_price k P /\
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\ FINITE R /\ ~(R = {}) /\
        (!a b c. a IN X /\ b IN Y /\ c IN R
                 ==> gl a b c IN ring_carrier k /\ gr a b c IN ring_carrier k)
        ==> P (tr_schanuel_tensor_price_raw_obj k
                (tr_tensor_layout_prod (tr_tensor_layout_wire x y X) (tr_tensor_layout_wire z w Y),
                 \q. ring_sum k R (\c. ring_mul k (gl (ixfst (ixfst q)) (ixsnd (ixsnd q)) c)
                                                  (gr (ixsnd (ixfst q)) (ixfst (ixsnd q)) c)))) <=
            rh_tensor_rate_crossing_cost k P x y w z m m'
              (tr_tensor_bits X) (tr_tensor_bits Y) (tr_tensor_bits R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`; `X:idx->bool`; `Y:idx->bool`;
                 `R:idx->bool`; `gl:idx->idx->idx->A`; `gr:idx->idx->idx->A`;
                 `x:S`; `y:S`; `w:S`; `z:S`; `m:S`; `m':S`] RH_TENSOR_RATE_CROSSING_CUT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:(S)layout#(idx->A)->real`;
    `tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X) (tr_tensor_layout_wire w z Y)`;
    `\q. ring_sum k R (\c. ring_mul k ((gl:idx->idx->idx->A) (ixfst (ixfst q)) (ixfst (ixsnd q)) c)
                                     ((gr:idx->idx->idx->A) (ixsnd (ixfst q)) (ixsnd (ixsnd q)) c))`;
    `tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X) (tr_tensor_layout_wire z w Y)`;
    `\q. ixpair (ixfst q) (ixpair (ixsnd (ixsnd q)) (ixfst (ixsnd q)))`]
   RH_TENSOR_RATE_CROSSING_CHARGE_PULL) THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN ASM_SMT_TAC[tr_schanuel_tensor_price_raw; RING_SUM;
    tr_tensor_layout_local; tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
    TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPROD_FST_SND]);;

let RH_TENSOR_RATE_CROSSING_CHARGE_ADD = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) L t1 t2 (Is:B->bool) g.
        tr_schanuel_tensor_price_is_price k P /\
        tr_schanuel_tensor_price_raw k (L,t1) /\ tr_schanuel_tensor_price_raw k (L,t2) /\
        FINITE Is /\ tr_tensor_layout_supp L SUBSET IMAGE g Is
        ==> P (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_add k (t1 x) (t2 x))) <=
            max (P (tr_schanuel_tensor_price_raw_obj k (L,t1)))
                (P (tr_schanuel_tensor_price_raw_obj k (L,t2))) +
            tr_schanuel_tensor_price_price_width k P Is g`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2_EQ THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`; `L:(S)layout`; `ixnums 2`;
                 `\j x. if j = Ixn 0 then (t1:idx->A) x else t2 x`; `Is:B->bool`; `g:B->S`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_SUMMATION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw]) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2 THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; REAL_MUL_RID] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(S)layout)
        ==> ring_sum k {Ixn 0, Ixn 1} (\j. if j = Ixn 0 then (t1:idx->A) x else t2 x) =
            ring_add k (t1 x) (t2 x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
      RING_SUM_SING; TR_BASIC_IDX_INJ; ARITH_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR]);;

let RH_TENSOR_RATE_CROSSING_ENCODE = prove
 (`!s:B->bool. FINITE s ==> ?e:B->idx. !x y. x IN s /\ y IN s /\ e x = e y ==> x = y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_COUNTABLE) THEN
  REWRITE_TAC[COUNTABLE; ge_c; le_c; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:B->num`) THEN EXISTS_TAC `\x:B. Ixn (f x)` THEN
  ASM_REWRITE_TAC[TR_BASIC_IDX_INJ]);;

let RH_TENSOR_RATE_CROSSING_EXT3 = prove
 (`!(k:A ring) (e1:B->idx) (e2:C->idx) (e3:D->idx) s1 s2 s3 (g:B->C->D->int).
        (!x y. x IN s1 /\ y IN s1 /\ e1 x = e1 y ==> x = y) /\
        (!x y. x IN s2 /\ y IN s2 /\ e2 x = e2 y ==> x = y) /\
        (!x y. x IN s3 /\ y IN s3 /\ e3 x = e3 y ==> x = y)
        ==> ?f. (!a b c. f a b c IN ring_carrier k) /\
                (!x y z. x IN s1 /\ y IN s2 /\ z IN s3
                         ==> f (e1 x) (e2 y) (e3 z) = ring_of_int k (g x y z))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\a b c. ring_of_int (k:A ring)
                 ((g:B->C->D->int) (@x. x IN s1 /\ (e1:B->idx) x = a)
                    (@y. y IN s2 /\ (e2:C->idx) y = b) (@z. z IN s3 /\ (e3:D->idx) z = c))` THEN
  ASM_SMT_TAC[RING_OF_INT]);;

let RH_TENSOR_RATE_CROSSING_WORKS = prove
 (`!(k:A ring) (h:num) (e:num) (s:int).
        ?(X:idx->bool) (Y:idx->bool) (R:idx->bool) (R':idx->bool)
         (fl:idx->idx->idx->A) (fr:idx->idx->idx->A) (gl:idx->idx->idx->A) (gr:idx->idx->idx->A).
          FINITE X /\ FINITE Y /\ FINITE R /\ FINITE R' /\
          CARD X = CARD (tr_shared_spectral_books_fermion_label h) /\
          CARD Y = CARD (tr_shared_spectral_books_fermion_states (&e)) /\
          CARD R = (h + 1) EXP 3 *
                   CARD (tr_shared_spectral_books_fermion_states (&e + &h + &2 * s)) /\
          CARD R' = (h + 1) EXP 3 *
                    CARD (tr_shared_spectral_books_fermion_states (&e + &h - &2 * s)) /\
          (!a b c. fl a b c IN ring_carrier k /\ fr a b c IN ring_carrier k /\
                   gl a b c IN ring_carrier k /\ gr a b c IN ring_carrier k) /\
          (!a1 a2 b1 b2. a1 IN X /\ a2 IN X /\ b1 IN Y /\ b2 IN Y
             ==> ring_mul k (if a1 = a2 then ring_1 k else ring_0 k)
                            (if b1 = b2 then ring_1 k else ring_0 k) =
                 ring_add k (ring_sum k R (\c. ring_mul k (fl a1 b1 c) (fr a2 b2 c)))
                            (ring_sum k R' (\c. ring_mul k (gl a1 b2 c) (gr a2 b1 c))))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `h:num` TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_LEFT_INVERSE) THEN
  DISCH_THEN(X_CHOOSE_TAC `bm:(num->bool)->(num->bool)->int`) THEN
  MP_TAC(ISPECL [`tr_shared_spectral_books_fermion_pairing`;
                 `tr_shared_spectral_books_fermion_block_mode`;
                 `h:num`; `e:num`; `s:int`; `bm:(num->bool)->(num->bool)->int`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_INTEGRAL_FACTORS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFFICIENT_IDENTITY_PAIRING_BLOCK_MODE;
     tr_shared_spectral_books_fermion_pairing; tr_shared_spectral_books_fermion_state_minor];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pl:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int`
   (X_CHOOSE_THEN `pr:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int`
   (X_CHOOSE_THEN `ml:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int`
   (X_CHOOSE_THEN `mr:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int` MP_TAC)))) THEN
  ABBREV_TAC `LL = tr_shared_spectral_books_fermion_label h` THEN
  ABBREV_TAC `SS = tr_shared_spectral_books_fermion_states (&e)` THEN
  ABBREV_TAC `PP = tr_shared_spectral_books_fermion_channel h (tr_shared_spectral_books_fermion_states (&e + &h + &2 * s))` THEN
  ABBREV_TAC `MM = tr_shared_spectral_books_fermion_channel h (tr_shared_spectral_books_fermion_states (&e + &h - &2 * s))` THEN
  DISCH_THEN(LABEL_TAC "F") THEN
  SUBGOAL_THEN `FINITE (LL:(num->bool)->bool) /\ FINITE (SS:(num->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_shared_spectral_books_fermion_label; FINITE_DELETE;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:num`; `tr_shared_spectral_books_fermion_states (&e + &h + &2 * s)`] TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_CHANNEL) THEN
  MP_TAC(ISPECL [`h:num`; `tr_shared_spectral_books_fermion_states (&e + &h - &2 * s)`] TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_CHANNEL) THEN
  ASM_REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun (s,e) -> MP_TAC(ISPEC s RH_TENSOR_RATE_CROSSING_ENCODE) THEN
                          ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC e))
   [`LL:(num->bool)->bool`,`eL:(num->bool)->idx`;
    `SS:(num->bool)->bool`,`eS:(num->bool)->idx`;
    `PP:(num#num)#(num#(num->bool))->bool`,`eP:(num#num)#(num#(num->bool))->idx`;
    `MM:(num#num)#(num#(num->bool))->bool`,`eM:(num#num)#(num#(num->bool))->idx`] THEN
  MAP_EVERY (fun (e3,s3,gs) ->
    MP_TAC(ISPECL [`k:A ring`; `eL:(num->bool)->idx`; `eS:(num->bool)->idx`; e3;
                   `LL:(num->bool)->bool`; `SS:(num->bool)->bool`; s3]
      RH_TENSOR_RATE_CROSSING_EXT3) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      MAP_EVERY (fun (g,f) -> X_CHOOSE_THEN f STRIP_ASSUME_TAC (SPEC g th)) gs))
   [`eP:(num#num)#(num#(num->bool))->idx`,`PP:(num#num)#(num#(num->bool))->bool`,
    [`pl:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int`,`fl:idx->idx->idx->A`;
     `pr:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int`,`fr:idx->idx->idx->A`];
    `eM:(num#num)#(num#(num->bool))->idx`,`MM:(num#num)#(num#(num->bool))->bool`,
    [`ml:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int`,`gl:idx->idx->idx->A`;
     `mr:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int`,`gr:idx->idx->idx->A`]] THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (eL:(num->bool)->idx) LL`; `IMAGE (eS:(num->bool)->idx) SS`;
    `IMAGE (eP:(num#num)#(num#(num->bool))->idx) PP`;
    `IMAGE (eM:(num#num)#(num#(num->bool))->idx) MM`;
    `fl:idx->idx->idx->A`; `fr:idx->idx->idx->A`; `gl:idx->idx->idx->A`; `gr:idx->idx->idx->A`] THEN
  EVERY_ASSUM(fun th ->
    try ASM_SIMP_TAC[FINITE_IMAGE; MATCH_MP RING_SUM_IMAGE th;
                     MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CARD_IMAGE_INJ) th]
    with Failure _ -> ALL_TAC) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `i1:num->bool` THEN DISCH_TAC THEN X_GEN_TAC `i2:num->bool` THEN DISCH_TAC THEN
  X_GEN_TAC `s1:num->bool` THEN DISCH_TAC THEN X_GEN_TAC `s2:num->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `((eL:(num->bool)->idx) i1 = eL i2 <=> i1 = i2) /\
                ((eS:(num->bool)->idx) s1 = eS s2 <=> s1 = s2)`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  TRANS_TAC EQ_TRANS `ring_of_int (k:A ring) (tr_shared_spectral_books_fermion_factors_entry PP MM
    (pl:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int) pr
    (ml:(num->bool)->(num->bool)->(num#num)#(num#(num->bool))->int) mr i1 i2 s1 s2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_OF_INT_0; RING_OF_INT_1; RING_MUL_LID; RING_MUL_LZERO; RING_0;
     RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_factors_entry; RING_OF_INT_ADD] THEN
  ASM_SIMP_TAC[RING_OF_INT_ISUM; RING_OF_INT_MUL] THEN
  BINOP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let RH_TENSOR_RATE_CROSSING_SHIFTED = prove
 (`!(k:A ring) t u d.
        &0 < t /\ &0 < u /\ --(t pow 2 + u pow 2) < d /\ d < t pow 2 + u pow 2
        ==> ?xs ys rs rs'.
              (xs ---> t) sequentially /\ (ys ---> u) sequentially /\
              (rs ---> sqrt(t pow 2 + u pow 2 + d)) sequentially /\
              (rs' ---> sqrt(t pow 2 + u pow 2 - d)) sequentially /\
              eventually (\n. 0 < n /\
                 ?(X:idx->bool) (Y:idx->bool) (R:idx->bool) (R':idx->bool)
                  (fl:idx->idx->idx->A) (fr:idx->idx->idx->A) (gl:idx->idx->idx->A)
                  (gr:idx->idx->idx->A).
                   FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\
                   FINITE R /\ ~(R = {}) /\ FINITE R' /\ ~(R' = {}) /\
                   tr_tensor_bits X = xs n * &n /\ tr_tensor_bits Y = ys n * &n /\
                   tr_tensor_bits R = rs n * &n /\ tr_tensor_bits R' = rs' n * &n /\
                   (!a b c. fl a b c IN ring_carrier k /\ fr a b c IN ring_carrier k /\
                            gl a b c IN ring_carrier k /\ gr a b c IN ring_carrier k) /\
                   (!a1 a2 b1 b2. a1 IN X /\ a2 IN X /\ b1 IN Y /\ b2 IN Y
                      ==> ring_mul k (if a1 = a2 then ring_1 k else ring_0 k)
                                     (if b1 = b2 then ring_1 k else ring_0 k) =
                          ring_add k (ring_sum k R (\c. ring_mul k (fl a1 b1 c) (fr a2 b2 c)))
                                     (ring_sum k R' (\c. ring_mul k (gl a1 b2 c) (gr a2 b1 c)))))
              sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_SCALED_DIMENSIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->num` (X_CHOOSE_THEN `e:num->num`
    (X_CHOOSE_THEN `s:num->int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`\n. log(&(CARD(tr_shared_spectral_books_fermion_label ((h:num->num) n)))) / log(&2) / &n`;
    `\n. log(&(CARD(tr_shared_spectral_books_fermion_states (&((e:num->num) n))))) / log(&2) / &n`;
    `\n. log(&(((h:num->num) n + 1) EXP 3 * CARD(tr_shared_spectral_books_fermion_states (&((e:num->num) n) + &(h n) + &2 * (s:num->int) n)))) / log(&2) / &n`;
    `\n. log(&(((h:num->num) n + 1) EXP 3 * CARD(tr_shared_spectral_books_fermion_states (&((e:num->num) n) + &(h n) - &2 * (s:num->int) n)))) / log(&2) / &n`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
         [`\n. ((h:num->num) n + 1) EXP 3 *
           CARD(tr_shared_spectral_books_fermion_states
                (&((e:num->num) n) + &(h n) + &2 * (s:num->int) n))`;
          `sqrt(t pow 2 + u pow 2 + d)`]
         TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LOG_SEQ_POS) THEN
  MP_TAC(ISPECL
         [`\n. ((h:num->num) n + 1) EXP 3 *
           CARD(tr_shared_spectral_books_fermion_states
                (&((e:num->num) n) + &(h n) - &2 * (s:num->int) n))`;
          `sqrt(t pow 2 + u pow 2 - d)`]
         TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LOG_SEQ_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < sqrt(t pow 2 + u pow 2 + d) /\ &0 < sqrt(t pow 2 + u pow 2 - d)`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually (\n. 0 < n /\ (0 < CARD(tr_shared_spectral_books_fermion_label ((h:num->num) n)) /\ 0 < CARD(tr_shared_spectral_books_fermion_states (&((e:num->num) n)))) /\
                    ~(((h:num->num) n + 1) EXP 3 * CARD(tr_shared_spectral_books_fermion_states (&((e:num->num) n) + &(h n) - &2 * (s:num->int) n)) = 0) /\ ~(((h:num->num) n + 1) EXP 3 * CARD(tr_shared_spectral_books_fermion_states (&((e:num->num) n) + &(h n) + &2 * (s:num->int) n)) = 0)) sequentially`
  MP_TAC THENL
   [ASM_REWRITE_TAC[EVENTUALLY_AND; EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `1` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `n:num` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:num->num) n`; `(e:num->num) n`; `(s:num->int) n`]
    RH_TENSOR_RATE_CROSSING_WORKS) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN ASM_SMT_TAC[CARD_CLAUSES; tr_tensor_bits;
    REAL_DIV_RMUL]);;

let RH_TENSOR_RATE_CROSSING_STEP = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) x y z w p p' m m'
    (X:idx->bool) (Y:idx->bool) (R:idx->bool) (R':idx->bool)
    (fl:idx->idx->idx->A) (fr:idx->idx->idx->A) (gl:idx->idx->idx->A) (gr:idx->idx->idx->A).
        tr_schanuel_tensor_price_is_price k P /\
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\
        FINITE R /\ ~(R = {}) /\ FINITE R' /\ ~(R' = {}) /\
        (!a b c. fl a b c IN ring_carrier k /\ fr a b c IN ring_carrier k /\
                 gl a b c IN ring_carrier k /\ gr a b c IN ring_carrier k) /\
        (!a1 a2 b1 b2. a1 IN X /\ a2 IN X /\ b1 IN Y /\ b2 IN Y
           ==> ring_mul k (if a1 = a2 then ring_1 k else ring_0 k)
                          (if b1 = b2 then ring_1 k else ring_0 k) =
               ring_add k (ring_sum k R (\c. ring_mul k (fl a1 b1 c) (fr a2 b2 c)))
                          (ring_sum k R' (\c. ring_mul k (gl a1 b2 c) (gr a2 b1 c))))
        ==> tr_schanuel_tensor_price_price_d k P x y * tr_tensor_bits X +
            tr_schanuel_tensor_price_price_d k P z w * tr_tensor_bits Y <=
            max (rh_tensor_rate_crossing_cost k P x y z w p p'
                   (tr_tensor_bits X) (tr_tensor_bits Y) (tr_tensor_bits R))
                (rh_tensor_rate_crossing_cost k P x y w z m m'
                   (tr_tensor_bits X) (tr_tensor_bits Y) (tr_tensor_bits R')) +
            tr_schanuel_tensor_price_price_width k P {x,y,z,w} (\s:S. s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_THEN(LABEL_TAC "works") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_CROSSING_CUT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(S)layout#(idx->A)->real`; `X:idx->bool`; `Y:idx->bool`;
                 `R':idx->bool`; `gl:idx->idx->idx->A`; `gr:idx->idx->idx->A`;
                 `x:S`; `y:S`; `z:S`; `w:S`; `m:S`; `m':S`]
    RH_TENSOR_RATE_CROSSING_CUT_REV) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `e <= max u v + wd ==> v <= c2 ==> u <= c1 ==> e <= max c1 c2 + wd`) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RH_TENSOR_RATE_CROSSING_CHARGE_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw; RING_SUM; FINITE_INSERT; FINITE_EMPTY;
                    IMAGE_ID] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL t TR_TENSOR_LAYOUT_SUPP_PROD))
     [[`tr_tensor_layout_wire (x:S) y X`; `tr_tensor_layout_wire (z:S) w Y`];
      [`tr_tensor_layout_atom (x:S) X`; `tr_tensor_layout_atom (y:S) X`];
      [`tr_tensor_layout_atom (z:S) Y`; `tr_tensor_layout_atom (w:S) Y`]] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL t TR_TENSOR_LAYOUT_SUPP_ATOM))
     [[`x:S`; `X:idx->bool`]; [`y:S`; `X:idx->bool`]; [`z:S`; `Y:idx->bool`];
      [`w:S`; `Y:idx->bool`]] THEN
    ASM_REWRITE_TAC[tr_tensor_layout_wire] THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
  TRANS_TAC EQ_TRANS `(P:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_raw_obj k
    (tr_schanuel_tensor_price_raw_prod k (tr_schanuel_tensor_price_raw_edge k x y X)
    (tr_schanuel_tensor_price_raw_edge k z w Y)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_NE; TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE];
    AP_TERM_TAC THEN
    REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw_edge] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_FORALL_IN_IXPROD;
      IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY;
      TR_TENSOR_WIRE_APPLY]]);;

let RH_TENSOR_RATE_CROSSING_ARITH = prove
 (`!n b c1 c2 W.
        &0 < n /\ n * b <= max (n * c1) (n * c2) + W ==> b <= max c1 c2 + W * inv n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `n:real` THEN
  ASM_SIMP_TAC[REAL_ADD_LDISTRIB; REAL_FIELD `&0 < n ==> n * W * inv n = W`] THEN
  SUBGOAL_THEN `max (n * c1) (n * c2) <= n * max c1 c2` MP_TAC THENL
   [ASM_SMT_TAC[REAL_MAX_LE; REAL_LE_LMUL]; ASM_REAL_ARITH_TAC]);;

let RH_TENSOR_RATE_CROSSING_CROSSING = prove
 (`!(k:A ring) (P:(S)layout#(idx->A)->real) x y z w t u d p p' m m'.
        tr_schanuel_tensor_price_is_price k P /\
        &0 < t /\ &0 < u /\ --(t pow 2 + u pow 2) < d /\ d < t pow 2 + u pow 2
        ==> t * tr_schanuel_tensor_price_price_d k P x y +
            u * tr_schanuel_tensor_price_price_d k P z w <=
            max (rh_tensor_rate_crossing_cost k P x y z w p p' t u
                   (sqrt(t pow 2 + u pow 2 + d)))
                (rh_tensor_rate_crossing_cost k P x y w z m m' t u
                   (sqrt(t pow 2 + u pow 2 - d)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_CROSSING_SHIFTED) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:num->real` (X_CHOOSE_THEN `ys:num->real`
    (X_CHOOSE_THEN `rs:num->real` (X_CHOOSE_THEN `rs':num->real` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b + &0 ==> a <= b`) THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
  EXISTS_TAC `\n. (xs:num->real) n * tr_schanuel_tensor_price_price_d (k:A ring)
                          (P:(S)layout#(idx->A)->real) x y +
                  (ys:num->real) n * tr_schanuel_tensor_price_price_d k P z w` THEN
  EXISTS_TAC `\n. max (rh_tensor_rate_crossing_cost (k:A ring) (P:(S)layout#(idx->A)->real)
                         x y z w p p' ((xs:num->real) n) ((ys:num->real) n) ((rs:num->real) n))
                      (rh_tensor_rate_crossing_cost k P x y w z m m' (xs n) (ys n) ((rs':num->real) n)) +
                  tr_schanuel_tensor_price_price_width k P {x,y,z,w} (\s:S. s) * inv(&n)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REALLIM_ADD; REALLIM_RMUL];
    MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_MAX THEN ASM_SIMP_TAC[rh_tensor_rate_crossing_cost; REALLIM_ADD;
        REALLIM_RMUL];
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] EVENTUALLY_MONO)) THEN
  X_GEN_TAC `n:num` THEN BETA_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_CROSSING_STEP) THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_CROSSING_ARITH; rh_tensor_rate_crossing_cost]);;
