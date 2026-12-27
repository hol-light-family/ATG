(* ========================================================================= *)
(* Stretching sites, price extension. Asymptotic spans and transactions      *)
(* pulled back along a site map with retractions                             *)
(* (TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_UNMAP,                          *)
(* TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_RETRACT), round-robin           *)
(* balancing of bundles (TR_SCHANUEL_TENSOR_PRICE_BALANCE), and the stretch  *)
(* theorem: a price can be extended to new sites, bounded by the average     *)
(* cost of moving the sites back along two retractions                       *)
(* (TR_SCHANUEL_TENSOR_PRICE_STRETCH, the stretch law of the price laws).    *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml,                       *)
(* Tensor/tr_schanuel_tensor_price_menu.ml,                                  *)
(* Tensor/tr_schanuel_tensor_price_labels.ml,                                *)
(* Tensor/tr_tensor_tropical_separation.ml).                                 *)
(* - In TR_SCHANUEL_TENSOR_PRICE_STRETCH_FINITE and                          *)
(*   TR_SCHANUEL_TENSOR_PRICE_STRETCH the old and the new sites are finite   *)
(*   nonempty site sets s (sites S) and t (sites T; named u in               *)
(*   TR_SCHANUEL_TENSOR_PRICE_STRETCH_FINITE, where t are the weights): i    *)
(*   maps s into t, the retractions map t into s and satisfy f (i a) = a for *)
(*   a in s; that q extends p is                                             *)
(*   q (tr_schanuel_tensor_price_obj_map k i x) = p x for objects x          *)
(*   supported in s, and the bound is stated for objects supported in t. The *)
(*   real parameter of TR_SCHANUEL_TENSOR_PRICE_STRETCH is r.                *)
(* - TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_UNMAP and                      *)
(*   TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_RETRACT (internal) are        *)
(*   stated with the left inverse required on a site set s containing the    *)
(*   supports; in TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_UNMAP the         *)
(*   condition on the packets is stated for objects supported in s.          *)
(* - TR_SCHANUEL_TENSOR_PRICE_BALANCE: the weights are a function w on the   *)
(*   numbers below j * m (j, not k: k is a ring elsewhere), and the          *)
(*   rearrangement is a BIJ from the pairs (i,l) with i < m, l < j onto      *)
(*   these numbers.                                                          *)
(* - The index sets of the weights are finite nonempty sets Is of any type;  *)
(*   the sums are sum over Is.                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pulling back spans and transactions.                                      *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_OBJ_SUPP_POW = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) n.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_supp k (tr_schanuel_tensor_price_obj_pow k x n)
            SUBSET tr_schanuel_tensor_price_obj_supp k x`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_ZERO; SUBSET_EMPTY] THEN
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
             TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_SUPP_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN;
             TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
             TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_pow] THEN
  TRANS_TAC SUBSET_TRANS `tr_tensor_layout_supp (FST (tr_schanuel_tensor_price_raw_power (k:A ring)
    (x:(S)layout#(idx->A)) n))` THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ_LE; tr_schanuel_tensor_price_raw_power;
    tr_schanuel_tensor_price_raw_pi; GSYM tr_tensor_layout_pow; tr_schanuel_tensor_price_obj_supp;
    TR_TENSOR_LAYOUT_SUPP_POW]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_UNMAP = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) (i:S->S') (f:S'->S) Y Z s.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        Y SUBSET tr_schanuel_tensor_price_obj k /\
        Z SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET s /\
        (!a. a IN s ==> f (i a) = a) /\
        tr_schanuel_tensor_price_asymptotic_span k
          (tr_schanuel_tensor_price_obj_map k i x) Y /\
        (!n y. y IN tr_schanuel_tensor_price_obj k /\
               tr_schanuel_tensor_price_obj_supp k y SUBSET s /\
               (n,tr_schanuel_tensor_price_obj_map k i y) IN
               tr_schanuel_tensor_price_packets k Y
               ==> (n,y) IN tr_schanuel_tensor_price_packets k Z)
        ==> tr_schanuel_tensor_price_asymptotic_span k x Z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_span] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `e:real`] o
    GEN_REWRITE_RULE I [tr_schanuel_tensor_price_asymptotic_span]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Al:num#((S')layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `N:num` (LABEL_TAC "N"))))) THEN
  SUBGOAL_THEN `!l z. (l,z) IN (Al:num#((S')layout#(idx->A))->bool)
                      ==> z IN tr_schanuel_tensor_price_obj (k:A ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(Al:num#((S')layout#(idx->A))->bool) SUBSET
                 tr_schanuel_tensor_price_packets (k:A ring) Y` THEN
    SIMP_TAC[SUBSET; tr_schanuel_tensor_price_packets; IN_ELIM_THM; FORALL_PAIR_THM];
    ALL_TAC] THEN
  EXISTS_TAC
   `{p:num#((S)layout#(idx->A)) |
       SND p IN tr_schanuel_tensor_price_obj (k:A ring) /\
       tr_schanuel_tensor_price_obj_supp k (SND p) SUBSET s /\
       (FST p,tr_schanuel_tensor_price_obj_map k (i:S->S') (SND p)) IN
       (Al:num#((S')layout#(idx->A))->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\q:num#((S')layout#(idx->A)).
                         (FST q,tr_schanuel_tensor_price_obj_map (k:A ring) (f:S'->S) (SND q)))
                      (Al:num#((S')layout#(idx->A))->bool)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_RETRACT];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "N" (ASSUME_TAC o C MP (ASSUME `(N:num) <= n`) o SPEC `n:num`) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_PRUNE THEN
  EXISTS_TAC `{y:(S)layout#(idx->A) |
                y IN tr_schanuel_tensor_price_obj (k:A ring) /\
                ~(y = tr_schanuel_tensor_price_obj_zero k) /\
                tr_schanuel_tensor_price_obj_map k (i:S->S') y IN
                tr_schanuel_tensor_price_words k
                  (Al:num#((S')layout#(idx->A))->bool) n}` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_UNMAP; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_POW];
    X_GEN_TAC `y:(S)layout#(idx->A)` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUALITY_WORD_UNMAP_ON THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_EXTENSION_OBJ_SUPP_POW]]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SET_POW_MUL_SING = prove
 (`!(k:A ring) (W:(S)layout#(idx->A)->bool) s.
        W SUBSET tr_schanuel_tensor_price_obj k /\ s IN tr_schanuel_tensor_price_obj k
        ==> !n w. w IN tr_schanuel_tensor_price_set_pow k
                         (tr_schanuel_tensor_price_set_mul k {s} W) n <=>
                  ?v. v IN tr_schanuel_tensor_price_set_pow k W n /\
                      w = tr_schanuel_tensor_price_obj_mul k
                            (tr_schanuel_tensor_price_obj_pow k s n) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y v u. x IN tr_schanuel_tensor_price_obj (k:A ring) /\
              y IN tr_schanuel_tensor_price_obj k /\
              v IN tr_schanuel_tensor_price_obj k /\
              u IN tr_schanuel_tensor_price_obj k
              ==> tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_obj_mul k x v)
                    (tr_schanuel_tensor_price_obj_mul k y (u:(S)layout#(idx->A))) =
                  tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_obj_mul k x y)
                    (tr_schanuel_tensor_price_obj_mul k v u)`
  (LABEL_TAC "ac") THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
                TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN];
    ALL_TAC] THEN
  X_GEN_TAC `w:(S)layout#(idx->A)` THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; IN_SING;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_IMAGE_MAP_CONGR = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) s (f:S->S') g.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        (!x. x IN U ==> tr_schanuel_tensor_price_obj_supp k x SUBSET s) /\
        (!a. a IN s ==> f a = g a)
        ==> IMAGE (tr_schanuel_tensor_price_obj_map k f) U =
            IMAGE (tr_schanuel_tensor_price_obj_map k g) U`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN (u:(S)layout#(idx->A)->bool)
         ==> (f:(S)layout#(idx->A)->(S')layout#(idx->A)) x = g x)
    ==> IMAGE f u = IMAGE g u`) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_RETRACT = prove
 (`!(k:A ring) (i:S->S') (U:(S)layout#(idx->A)->bool) Z Y s
    (Is:B->bool) (f:B->S'->S).
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        Z SUBSET tr_schanuel_tensor_price_obj k /\
        Y SUBSET tr_schanuel_tensor_price_obj k /\
        (!x. x IN U ==> tr_schanuel_tensor_price_obj_supp k x SUBSET s) /\
        tr_schanuel_tensor_price_asymptotic_order k
          (IMAGE (tr_schanuel_tensor_price_obj_map k i) U) Y /\
        FINITE Is /\ ~(Is = {}) /\
        (!j a. j IN Is /\ a IN s ==> f j (i a) = a) /\
        (!m y. y IN tr_schanuel_tensor_price_set_pow k Y m
               ==> ?j. j IN Is /\
                       tr_schanuel_tensor_price_obj_map k (f j) y IN
                       tr_schanuel_tensor_price_set_pow k Z m)
        ==> tr_schanuel_tensor_price_asymptotic_order k U Z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_order] THEN
  MAP_EVERY X_GEN_TAC [`t:idx->bool`; `r:S->idx`; `m:num`; `x:(idx)layout#(idx->A)`;
                       `s0:(idx)layout#(idx->A)`; `z:(idx)layout#(idx->A)`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `j0:B` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC `d = \a:idx. ixfun (Is:B->bool) (\j:B. a)` THEN
  ABBREV_TAC `b = \c:S'. ixfun (Is:B->bool) (\j:B. (r:S->idx) ((f:B->S'->S) j c))` THEN
  SUBGOAL_THEN `!a j. j IN Is ==> ixapp (Is:B->bool) ((d:idx->idx) a) j = a` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
  SUBGOAL_THEN `!c j. j IN Is ==> ixapp (Is:B->bool) ((b:S'->idx) c) j = (r:S->idx) ((f:B->S'->S) j c)`
  ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN t ==> (d:idx->idx) a IN ixpi (Is:B->bool) (\j. t)`
  (LABEL_TAC "dpi") THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. (b:S'->idx) c IN ixpi (Is:B->bool) (\j. t)` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN s ==> (b:S'->idx) ((i:S->S') a) = (d:idx->idx) ((r:S->idx) a)`
  ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN EXPAND_TAC "d" THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (r:S->idx)) U SUBSET
    tr_schanuel_tensor_price_obj k /\
    IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (r:S->idx)) Z SUBSET
    tr_schanuel_tensor_price_obj k /\
    IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (b:S'->idx)) Y SUBSET
    tr_schanuel_tensor_price_obj k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:(idx)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:idx`,`:S'`] TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_UNMAP) THEN
  MAP_EVERY EXISTS_TAC
   [`d:idx->idx`; `\u:idx. ixapp (Is:B->bool) u j0`;
    `tr_schanuel_tensor_price_set_mul (k:A ring)
       {tr_schanuel_tensor_price_obj_map k (d:idx->idx) (s0:(idx)layout#(idx->A))}
       (tr_schanuel_tensor_price_set_pow k
          (IMAGE (tr_schanuel_tensor_price_obj_map k (b:S'->idx)) Y) m)`;
    `t:idx->bool`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
                TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET THEN
    ASM_SIMP_TAC[SING_SUBSET; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_schanuel_tensor_price_asymptotic_order]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ixpi (Is:B->bool) (\j:B. (t:idx->bool))`; `b:S'->idx`; `m:num`;
      `tr_schanuel_tensor_price_obj_map (k:A ring) (d:idx->idx) (x:(idx)layout#(idx->A))`;
      `tr_schanuel_tensor_price_obj_map (k:A ring) (d:idx->idx) (s0:(idx)layout#(idx->A))`;
      `tr_schanuel_tensor_price_obj_map (k:A ring) (d:idx->idx) (z:(idx)layout#(idx->A))`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; TR_BASIC_IXPI_EQ_EMPTY;
                 TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (b:S'->idx))
          (IMAGE (tr_schanuel_tensor_price_obj_map k (i:S->S')) U) =
        IMAGE (tr_schanuel_tensor_price_obj_map k (d:idx->idx))
          (IMAGE (tr_schanuel_tensor_price_obj_map k (r:S->idx)) U)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM IMAGE_o; o_DEF; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP; ETA_AX] THEN
        MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_EXTENSION_IMAGE_MAP_CONGR THEN
        EXISTS_TAC `s:S->bool` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE; FUN_IN_IMAGE];
      USE_THEN "dpi" MP_TAC THEN
      UNDISCH_TAC `tr_schanuel_tensor_price_obj_supp (k:A ring) (s0:(idx)layout#(idx->A))
                   SUBSET t` THEN
      SET_TAC[];
      USE_THEN "dpi" MP_TAC THEN
      UNDISCH_TAC `tr_schanuel_tensor_price_obj_supp (k:A ring) (z:(idx)layout#(idx->A))
                   SUBSET t` THEN
      SET_TAC[];
      ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MAP;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `u:(idx)layout#(idx->A)`] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?v y'. y' IN tr_schanuel_tensor_price_set_pow (k:A ring) (Y:(S')layout#(idx->A)->bool)
                   (m * n) /\
           v = tr_schanuel_tensor_price_obj_map k (b:S'->idx) y' /\
           (y:(idx)layout#(idx->A)) =
           tr_schanuel_tensor_price_obj_mul k
             (tr_schanuel_tensor_price_obj_pow k
                (tr_schanuel_tensor_price_obj_map k (d:idx->idx) (s0:(idx)layout#(idx->A))) n)
             v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SET_POW_MUL_SING;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
     TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW; TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE;
     IN_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m * n:num`; `y':(S')layout#(idx->A)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y':(S')layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN tr_schanuel_tensor_price_obj (k:A ring)
        ==> tr_schanuel_tensor_price_obj_map k (\v:idx. ixapp (Is:B->bool) v j)
              (tr_schanuel_tensor_price_obj_map k (d:idx->idx) w) = w`
  (LABEL_TAC "back") THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID];
    ALL_TAC] THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_map (k:A ring) (\v:idx. ixapp (Is:B->bool) v j)
                (y:(idx)layout#(idx->A))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MAP; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
      TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
      TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET]] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SET_POW_MUL_SING;
               TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW;
               GSYM TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE] THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_map (k:A ring) (r:S->idx)
                (tr_schanuel_tensor_price_obj_map k ((f:B->S'->S) j) (y':(S')layout#(idx->A)))` THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_POW; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Round-robin balancing.                                                    *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SORT = prove
 (`!(w:num->real) N.
        ?sg. BIJ sg {l | l < N} {l | l < N} /\
             !a b. a <= b /\ b < N ==> w (sg a) <= w (sg b)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\x y:num. (w:num->real) x < w y` TOPOLOGICAL_SORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MESON_TAC[REAL_LT_ANTISYM; REAL_LT_TRANS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`N:num`; `{l:num | l < N}`]) THEN
  REWRITE_TAC[HAS_SIZE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\l. (f:num->num) (l + 1)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `!l. l < N ==> (f:num->num) (l + 1) < N` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(f:num->num) (l + 1) IN {l:num | l < N}` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[FUN_IN_IMAGE; IN_NUMSEG];
      REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y < N ==> ?l. l < N /\ (f:num->num) (l + 1) = y` ASSUME_TAC THENL
   [X_GEN_TAC `y:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:num) IN IMAGE (f:num->num) (1..N)` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `q - 1` THEN ASM_SIMP_TAC[ARITH_RULE `1 <= q ==> q - 1 + 1 = q`] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`{l:num | l < N}`; `{l:num | l < N}`; `\l. (f:num->num) (l + 1)`]
      SURJECTIVE_IFF_INJECTIVE_GEN) THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; FORALL_IN_IMAGE];
    ASM_SMT_TAC[IN_NUMSEG]]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_GRID_LT = prove
 (`!m j i l:num. i < m /\ l < j ==> i + m * l < j * m`,
  REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `m * SUC l` THEN
  ASM_SMT_TAC[LE_MULT_LCANCEL]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_GRID_BIJ = prove
 (`!m j. BIJ (\p. FST p + m * SND p) ({i:num | i < m} CROSS {l:num | l < j})
             {x | x < j * m}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_CROSS; IN_ELIM_THM; FORALL_PAIR_THM;
              EXISTS_PAIR_THM; PAIR_EQ] THEN
  SUBGOAL_THEN `!i l:num. i < m /\ l < j ==> i + m * l < j * (m:num)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_EXTENSION_GRID_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[DIVMOD_UNIQ; RDIV_LT_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SUM_LT_ADD = prove
 (`!a m (f:num->real).
        sum {x | x < a + m} f = sum {x | x < a} f + sum {i | i < m} (\i. f (a + i))`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; SUM_CLAUSES_NUMSEG_LT; REAL_ADD_RID] THEN
  REAL_ARITH_TAC);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_GRID_SUM = prove
 (`!m j (f:num->real).
        sum {x | x < j * m} f =
        sum {i | i < m} (\i. sum {l | l < j} (\l. f (i + m * l)))`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; SUM_CLAUSES_NUMSEG_LT; SUM_0;
                  TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SUM_LT_ADD] THEN
  SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT] THEN GEN_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[SUM_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SUM_SHIFT = prove
 (`!(B:num->real) n.
        sum {l | l < SUC n} B = B 0 + sum {l | l < n} (\l. B (SUC l))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES_NUMSEG_LT] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[SUM_CLAUSES_NUMSEG_LT]]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SHIFT_LE = prove
 (`!n (A:num->real) B M.
        (!l. l < n ==> A l <= B (l + 1)) /\ A n <= M /\ &0 <= B 0
        ==> sum {l | l < SUC n} A <= sum {l | l < SUC n} B + M`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 SUM_CLAUSES_NUMSEG_LT] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SUM_SHIFT] THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; SUM_LE]);;

let TR_SCHANUEL_TENSOR_PRICE_BALANCE = prove
 (`!j m (w:num->real) b M.
        0 < j /\
        (!l. l < j * m ==> &0 <= w l /\ w l <= M) /\
        sum {l | l < j * m} w <= &m * b
        ==> ?e. BIJ e ({i | i < m} CROSS {l | l < j}) {l | l < j * m} /\
                !i. i < m ==> sum {l | l < j} (\l. w (e (i,l))) <= b + M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num->real`; `(j:num) * m`] TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:num->num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT1 o
    REWRITE_RULE[INJ; SURJ; IN_ELIM_THM] o GEN_REWRITE_RULE I [BIJ]) THEN
  EXISTS_TAC `\p:num#num. (sg:num->num) (FST p + m * SND p)` THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_EXTENSION_GRID_BIJ) THEN
    UNDISCH_TAC `BIJ (sg:num->num) {l | l < j * m} {l | l < j * m}` THEN
    REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM; IN_CROSS; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                PAIR_EQ] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `0 < (m:num)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?j0. (j:num) = SUC j0` (X_CHOOSE_THEN `j0:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i':num. i' < m
         ==> sum {l | l < SUC j0} (\l. (w:num->real) (sg (i + m * l))) <=
             sum {l | l < SUC j0} (\l. w (sg (i' + m * l))) + M`
  ASSUME_TAC THENL
   [X_GEN_TAC `i':num` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_EXTENSION_SHIFT_LE THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_EXTENSION_GRID_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {i':num | i' < m} (\i'. sum {l | l < SUC j0} (\l. (w:num->real) (sg (i' + m * l)))) =
    sum {l | l < SUC j0 * m} (w:num->real)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_EXTENSION_GRID_SUM] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`w:num->real`; `sg:num->num`; `{l:num | l < SUC j0 * m}`]
      SUM_BIJECTION) THEN
    ASM_SMT_TAC[o_DEF; BIJ; INJ; SURJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i':num. sum {l | l < SUC j0} (\l. (w:num->real) (sg (i + m * l)))`;
                 `\i':num. sum {l | l < SUC j0} (\l. (w:num->real) (sg (i' + m * l))) + M`;
                 `{i':num | i' < m}`] SUM_LE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; SUM_ADD; SUM_CONST; CARD_NUMSEG_LT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&(m:num) * sum {l | l < SUC j0} (\l. (w:num->real) (sg (i + m * l))) <=
                &m * (b + M)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_OF_NUM_LT]);;

(* ------------------------------------------------------------------------- *)
(* Stretching.                                                               *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_SOME_LE_AVERAGE = prove
 (`!(Is:B->bool) t c.
        FINITE Is /\ ~(Is = {}) /\ (!j. j IN Is ==> &0 <= t j) /\
        sum Is t = &1
        ==> ?j. j IN Is /\ c j <= sum Is (\l. t l * c l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (c:B->real) Is` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `j:B` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC `j:B` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `sum Is (\l:B. t l * (c:B->real) j)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_RMUL; REAL_MUL_LID; REAL_LE_REFL];
    ASM_SMT_TAC[SUM_LE; REAL_LE_LMUL]]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_CROSS_INSERT = prove
 (`!(a:C) s (t:D->bool).
        (a INSERT s) CROSS t = IMAGE (\b. (a,b)) t UNION (s CROSS t)`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_INSERT; IN_UNION; IN_IMAGE;
              PAIR_EQ] THEN MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_OBJ_PRODUCT_CROSS = prove
 (`!(k:A ring) (s:C->bool) (t:D->bool) (h:C#D->(S)layout#(idx->A)).
        FINITE s /\ FINITE t /\
        (!a b. a IN s /\ b IN t ==> h (a,b) IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_product k (s CROSS t) h =
            tr_schanuel_tensor_price_obj_product k s
              (\a. tr_schanuel_tensor_price_obj_product k t (\b. h (a,b)))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[CROSS_EMPTY; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `s:C->bool`] THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_EXTENSION_CROSS_INSERT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_UNION o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN CONJ_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; FORALL_PAIR_THM; IN_INTER; IN_IMAGE; IN_CROSS;
                  NOT_IN_EMPTY; PAIR_EQ] THEN ASM_MESON_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; IN_UNION; IN_IMAGE; IN_CROSS; PAIR_EQ] THEN
      ASM_MESON_TAC[IN_INSERT]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
    IN_INSERT; TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_IMAGE; PAIR_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_OBJ_PRODUCT_GRID = prove
 (`!(k:A ring) m n (x:num->(S)layout#(idx->A)) e.
        BIJ e ({u | u < m} CROSS {l | l < n}) {l | l < n * m} /\
        (!l. l < n * m ==> x l IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_product k {l | l < n * m} x =
            tr_schanuel_tensor_price_obj_product k {u | u < m}
              (\u. tr_schanuel_tensor_price_obj_product k {l | l < n} (\l. x (e (u,l))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_CROSS; IN_ELIM_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `{l | l < n * m} = IMAGE (e:num#num->num) ({u | u < m} CROSS {l | l < n})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_CROSS; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:num#num->num`; `{u:num | u < m} CROSS {l:num | l < n}`;
                 `x:num->(S)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_IMAGE) THEN
  REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FORALL_PAIR_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_EXTENSION_OBJ_PRODUCT_CROSS; FINITE_NUMSEG_LT;
               IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS = prove
 (`!(k:A ring) (s:S->bool) m.
        m IN tr_schanuel_tensor_price_menu_on k s
        ==> m IN tr_schanuel_tensor_price_menu k /\ FINITE m /\
            m SUBSET tr_schanuel_tensor_price_obj k /\
            tr_schanuel_tensor_price_live k m /\
            (!x. x IN m ==> tr_schanuel_tensor_price_obj_supp k x SUBSET s)`,
  SIMP_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_STRETCH_CORE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) (f:B->T->S) (t:B->real)
    (Y:(T)layout#(idx->A)->bool) W b M n mm y.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Is /\ ~(Is = {}) /\ (!j. j IN Is ==> &0 <= t j) /\ sum Is t = &1 /\
        Y SUBSET tr_schanuel_tensor_price_obj k /\
        W IN tr_schanuel_tensor_price_menu k /\
        tr_schanuel_tensor_price_price_pay p W = M /\
        (!j y. j IN Is /\ y IN Y ==> tr_schanuel_tensor_price_obj_map k (f j) y IN W) /\
        (!y. y IN Y
             ==> sum Is (\j. t j * p (tr_schanuel_tensor_price_obj_map k (f j) y)) <= b) /\
        0 < n /\ y IN tr_schanuel_tensor_price_set_pow k Y (n * mm)
        ==> ?j. j IN Is /\
                tr_schanuel_tensor_price_obj_map k (f j) y IN
                tr_schanuel_tensor_price_set_pow k
                  {x | x IN tr_schanuel_tensor_price_set_pow k W n /\ p x <= &n * b + M} mm`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(W:(S)layout#(idx->A)->bool) SUBSET tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Y:(T)layout#(idx->A)->bool`; `n * mm:num`;
                 `y:(T)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_IN_SET_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(T)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Is:B->bool`; `t:B->real`;
                 `\j:B. sum {l | l < n * mm}
                          (\l. (p:(S)layout#(idx->A)->real)
                                 (tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j)
                                    ((w:num->(T)layout#(idx->A)) l)))`]
    TR_SCHANUEL_TENSOR_PRICE_SOME_LE_AVERAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "avg"))) THEN
  EXISTS_TAC `j:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sum {l | l < n * mm}
      (\l. (p:(S)layout#(idx->A)->real)
             (tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j)
                ((w:num->(T)layout#(idx->A)) l))) <= &mm * (&n * b)`
  ASSUME_TAC THENL
   [REMOVE_THEN "avg" (MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LE_TRANS)) THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC REAL_LE_TRANS `sum {l:num | l < n * mm} (\l. b)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; SUM_LE];
      ASM_SMT_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; REAL_OF_NUM_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `mm:num`;
                 `\l. (p:(S)layout#(idx->A)->real)
                        (tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j)
                           ((w:num->(T)layout#(idx->A)) l))`;
                 `&n * b`; `M:real`] TR_SCHANUEL_TENSOR_PRICE_BALANCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_PRICE_LE_PAY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num#num->num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[INJ; SURJ; IN_CROSS; IN_ELIM_THM;
      FORALL_PAIR_THM] o GEN_REWRITE_RULE I [BIJ]) THEN
  SUBGOAL_THEN `{x | x IN tr_schanuel_tensor_price_set_pow (k:A ring) W n /\
                     (p:(S)layout#(idx->A)->real) x <= &n * b + M} SUBSET
                tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_POW] THEN
  EXISTS_TAC `\u. tr_schanuel_tensor_price_obj_product (k:A ring) {l | l < n}
                    (\l. tr_schanuel_tensor_price_obj_map k ((f:B->T->S) j)
                           ((w:num->(T)layout#(idx->A)) ((e:num#num->num) (u,l))))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      TRANS_TAC REAL_LE_TRANS
       `sum {l | l < n}
          (\l. (p:(S)layout#(idx->A)->real)
                 (tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j)
                    ((w:num->(T)layout#(idx->A)) ((e:num#num->num) (u,l)))))` THEN
      CONJ_TAC THENL
       [MP_TAC(BETA_RULE(ISPECL
         [`k:A ring`; `p:(S)layout#(idx->A)->real`; `{l:num | l < n}`;
          `\l. tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j)
                  ((w:num->(T)layout#(idx->A)) ((e:num#num->num) (u,l)))`]
         TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD_LE)) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_MESON_TAC[SUBSET];
        ASM_SIMP_TAC[]]];
    SUBGOAL_THEN `!l. l < n * mm
                      ==> (w:num->(T)layout#(idx->A)) l IN tr_schanuel_tensor_price_obj k`
    ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(f:B->T->S) j`; `{i:num | i < n * mm}`;
                   `w:num->(T)layout#(idx->A)`]
      TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_PRODUCT) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `mm:num`; `n:num`;
                   `\l. tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j)
                          ((w:num->(T)layout#(idx->A)) l)`;
                   `e:num#num->num`]
      TR_SCHANUEL_TENSOR_PRICE_EXTENSION_OBJ_PRODUCT_GRID) THEN
    ASM_SMT_TAC[]]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_RETRACT_MENU = prove
 (`!(k:A ring) (Is:B->bool) (f:B->T->S) (Y:(T)layout#(idx->A)->bool) s u.
        field k /\ FINITE Is /\ ~(Is = {}) /\
        Y IN tr_schanuel_tensor_price_menu_on k u /\
        (!j c. j IN Is /\ c IN u ==> f j c IN s)
        ==> UNIONS (IMAGE (\j. IMAGE (tr_schanuel_tensor_price_obj_map k (f j)) Y) Is) IN
            tr_schanuel_tensor_price_menu_on k s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu; IN_ELIM_THM;
              tr_schanuel_tensor_price_live] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; FINITE_IMAGE];
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE; SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN THEN ASM SET_TAC[];
    FIRST_X_ASSUM(X_CHOOSE_TAC `j0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    SUBGOAL_THEN `(x:(T)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j0)
                  (x:(T)layout#(idx->A))` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO; IN_UNIONS; IN_IMAGE] THEN
    ASM_SMT_TAC[IN_IMAGE];
    ASM_SMT_TAC[IN_UNIONS; IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP]]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_CHEAP_MENU = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) W s n c.
        field k /\ W IN tr_schanuel_tensor_price_menu_on k s /\
        (?x. x IN tr_schanuel_tensor_price_set_pow k W n /\
             ~(x = tr_schanuel_tensor_price_obj_zero k) /\ p x <= c)
        ==> {x | x IN tr_schanuel_tensor_price_set_pow k W n /\ p x <= c} IN
            tr_schanuel_tensor_price_menu_on k s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_set_pow (k:A ring) W n IN
                tr_schanuel_tensor_price_menu_on k (s:S->bool)` MP_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_MENU_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu; IN_ELIM_THM;
              tr_schanuel_tensor_price_live] THEN
  ASM_SMT_TAC[FINITE_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_STRETCH_BOUND = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (s:S->bool) (u:T->bool)
    (i:S->T) (Is:B->bool) (f:B->T->S) (t:B->real) U Y b.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Is /\ ~(Is = {}) /\
        (!a. a IN s ==> i a IN u) /\
        (!j c. j IN Is /\ c IN u ==> f j c IN s) /\
        (!j a. j IN Is /\ a IN s ==> f j (i a) = a) /\
        (!j. j IN Is ==> &0 <= t j) /\ sum Is t = &1 /\
        U IN tr_schanuel_tensor_price_menu_on k s /\
        Y IN tr_schanuel_tensor_price_menu_on k u /\
        (!y. y IN Y
             ==> sum Is (\j. t j * p (tr_schanuel_tensor_price_obj_map k (f j) y))
                 <= b) /\
        tr_schanuel_tensor_price_asymptotic_order k
          (IMAGE (tr_schanuel_tensor_price_obj_map k i) U) Y
        ==> tr_schanuel_tensor_price_price_pay p U <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `U:(S)layout#(idx->A)->bool`]
    TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:T->bool`; `Y:(T)layout#(idx->A)->bool`]
    TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_EXTENSION_RETRACT_MENU) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `W = UNIONS (IMAGE (\j:B. IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring)
                                                ((f:B->T->S) j)) Y) Is)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!j y. j IN Is /\ y IN Y
                      ==> tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j)
                            (y:(T)layout#(idx->A)) IN W`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "W" THEN REWRITE_TAC[IN_UNIONS] THEN
    EXISTS_TAC `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j))
                  (Y:(T)layout#(idx->A)->bool)` THEN
    ASM_SMT_TAC[IN_IMAGE; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `W:(S)layout#(idx->A)->bool`]
    TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `M = tr_schanuel_tensor_price_price_pay (p:(S)layout#(idx->A)->real) W` THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_NONNEG];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_LE_OF_AMORTIZED THEN EXISTS_TAC `M:real` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `W:(S)layout#(idx->A)->bool`;
                 `s:S->bool`; `n:num`; `&n * b + M`]
    TR_SCHANUEL_TENSOR_PRICE_EXTENSION_CHEAP_MENU) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `tr_schanuel_tensor_price_live (k:A ring) (Y:(T)layout#(idx->A)->bool)` THEN
    REWRITE_TAC[tr_schanuel_tensor_price_live] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:(T)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(y0:(T)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Is:B->bool`; `t:B->real`;
                   `\j:B. (p:(S)layout#(idx->A)->real)
                            (tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j)
                               (y0:(T)layout#(idx->A)))`]
      TR_SCHANUEL_TENSOR_PRICE_SOME_LE_AVERAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j1:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `tr_schanuel_tensor_price_obj_pow (k:A ring)
                  (tr_schanuel_tensor_price_obj_map k ((f:B->T->S) j1)
                     (y0:(T)layout#(idx->A))) n` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_POW_MEM;
                 TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO;
                 TR_SCHANUEL_TENSOR_PRICE_PRICE_POW; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
                   TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= M ==> x <= y + M`) THEN ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  ABBREV_TAC `Z = {x | x IN tr_schanuel_tensor_price_set_pow (k:A ring) W n /\
                       (p:(S)layout#(idx->A)->real) x <= &n * b + M}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `Z:(S)layout#(idx->A)->bool`]
    TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`;
                 `tr_schanuel_tensor_price_set_pow (k:A ring) (U:(S)layout#(idx->A)->bool) n`]
    TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_POW] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_POW] THEN
  TRANS_TAC REAL_LE_TRANS `tr_schanuel_tensor_price_price_pay (p:(S)layout#(idx->A)->real) Z` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE] THEN EXPAND_TAC "Z" THEN
    SIMP_TAC[IN_ELIM_THM]] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_TX THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INST_TYPE [`:T`,`:S'`] TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_RETRACT) THEN
  MAP_EVERY EXISTS_TAC
   [`i:S->T`; `tr_schanuel_tensor_price_set_pow (k:A ring) (Y:(T)layout#(idx->A)->bool) n`;
    `s:S->bool`; `Is:B->bool`; `f:B->T->S`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_POW THEN ASM_REWRITE_TAC[SUBSET;
      FORALL_IN_IMAGE] THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`mm:num`; `y:(T)layout#(idx->A)`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW] THEN
  DISCH_TAC THEN
  EXPAND_TAC "Z" THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_EXTENSION_STRETCH_CORE THEN
  MAP_EVERY EXISTS_TAC [`t:B->real`; `Y:(T)layout#(idx->A)->bool`] THEN
  ASM_REWRITE_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_AVG_MUL_LE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) (f:B->T->S) (t:B->real) x y.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\
        (!j. j IN Is ==> &0 <= t j) /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k
        ==> sum Is (\j. t j * p (tr_schanuel_tensor_price_obj_map k (f j)
                                   (tr_schanuel_tensor_price_obj_mul k x y))) <=
            sum Is (\j. t j * p (tr_schanuel_tensor_price_obj_map k (f j) x)) +
            sum Is (\j. t j * p (tr_schanuel_tensor_price_obj_map k (f j) y))`,
  ASM_SMT_TAC[SUM_ADD; SUM_LE; REAL_ADD_LDISTRIB; REAL_LE_LMUL;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL; TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_EXTENSION_AVG_RETRACT = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) (f:B->T->S) (t:B->real)
    (i:S->T) s a.
        FINITE Is /\ sum Is t = &1 /\
        (!j a. j IN Is /\ a IN s ==> f j (i a) = a) /\
        a IN tr_schanuel_tensor_price_obj k /\ tr_schanuel_tensor_price_obj_supp k a SUBSET s
        ==> sum Is (\j. t j * p (tr_schanuel_tensor_price_obj_map k (f j)
                                   (tr_schanuel_tensor_price_obj_map k i a))) = p a`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `sum Is (\j:B. (t:B->real) j * (p:(S)layout#(idx->A)->real) a)` THEN
  ASM_SMT_TAC[SUM_EQ; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_RETRACT; SUM_RMUL]);;

let TR_SCHANUEL_TENSOR_PRICE_STRETCH_FINITE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (s:S->bool) (u:T->bool)
    (i:S->T) (Is:B->bool) (f:B->T->S) (t:B->real).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE s /\ ~(s = {}) /\ FINITE u /\ ~(u = {}) /\
        FINITE Is /\ ~(Is = {}) /\
        (!a. a IN s ==> i a IN u) /\
        (!j c. j IN Is /\ c IN u ==> f j c IN s) /\
        (!j a. j IN Is /\ a IN s ==> f j (i a) = a) /\
        (!j. j IN Is ==> &0 <= t j) /\ sum Is t = &1
        ==> ?q. tr_schanuel_tensor_price_is_price k q /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET s
                     ==> q (tr_schanuel_tensor_price_obj_map k i x) = p x) /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET u
                     ==> q x <= sum Is (\j. t j *
                                p (tr_schanuel_tensor_price_obj_map k (f j) x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD);
    ALL_TAC] THEN
  ABBREV_TAC `r = \x:(T)layout#(idx->A).
                    sum Is (\j:B. (t:B->real) j * (p:(S)layout#(idx->A)->real)
                      (tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j) x))` THEN
  SUBGOAL_THEN
   `!x:(T)layout#(idx->A). r x = sum Is (\j:B. (t:B->real) j *
       (p:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_obj_map (k:A ring) ((f:B->T->S) j) x))`
  (LABEL_TAC "r") THENL [EXPAND_TAC "r" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_schanuel_tensor_price_menu_on (k:A ring) (u:T->bool)`;
    `{tr_schanuel_tensor_price_obj_one (k:A ring):(T)layout#(idx->A)}`;
    `tr_schanuel_tensor_price_set_mul (k:A ring):((T)layout#(idx->A)->bool)->
        ((T)layout#(idx->A)->bool)->((T)layout#(idx->A)->bool)`;
    `(UNION):((T)layout#(idx->A)->bool)->((T)layout#(idx->A)->bool)->
        ((T)layout#(idx->A)->bool)`;
    `tr_schanuel_tensor_price_menu_r (k:A ring):((T)layout#(idx->A)->bool)->
        ((T)layout#(idx->A)->bool)->bool`;
    `{tr_schanuel_tensor_price_coin (k:A ring) (u:T->bool)}`;
    `(r:(T)layout#(idx->A)->real) (tr_schanuel_tensor_price_coin (k:A ring) (u:T->bool))`;
    `\(m:(T)layout#(idx->A)->bool) (b:real).
        ?A. A IN tr_schanuel_tensor_price_menu_on (k:A ring) (s:S->bool) /\
            IMAGE (tr_schanuel_tensor_price_obj_map k (i:S->T)) A = m /\
            tr_schanuel_tensor_price_price_pay (p:(S)layout#(idx->A)->real) A = b`;
    `\(m:(T)layout#(idx->A)->bool) (b:real).
        !x. x IN m ==> (r:(T)layout#(idx->A)->real) x <= b`]
   TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:T->bool`] TR_SCHANUEL_TENSOR_PRICE_MENU_SUP_DISTRIB) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:T->bool`] TR_SCHANUEL_TENSOR_PRICE_MENU_COMPATIBLE) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:T->bool`] TR_SCHANUEL_TENSOR_PRICE_COIN_UNIT) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_menu_ops] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[IN_SING; REAL_LE_REFL;
    FORALL_UNWIND_THM2] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_tropical_constraints] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ONE; IMAGE_CLAUSES;
          TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ONE; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE;
          TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE];
        MAP_EVERY X_GEN_TAC [`m:(T)layout#(idx->A)->bool`; `b:real`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `A0:(S)layout#(idx->A)->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))))) THEN
        REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:(S)layout#(idx->A)` THEN DISCH_TAC THEN
        MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_EXTENSION_AVG_RETRACT) THEN
        ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_LE_PAY;
          TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS];
        MAP_EVERY X_GEN_TAC [`m1:(T)layout#(idx->A)->bool`; `m2:(T)layout#(idx->A)->bool`;
                             `b1:real`; `b2:real`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (X_CHOOSE_THEN `A1:(S)layout#(idx->A)->bool` STRIP_ASSUME_TAC)
            (X_CHOOSE_THEN `A2:(S)layout#(idx->A)->bool` STRIP_ASSUME_TAC)))) THEN
        EXISTS_TAC `tr_schanuel_tensor_price_set_mul (k:A ring)
                      (A1:(S)layout#(idx->A)->bool) A2` THEN
        ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS;
          TR_SCHANUEL_TENSOR_PRICE_MENU_MUL; TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_IMAGE;
          TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL];
        MAP_EVERY X_GEN_TAC [`m1:(T)layout#(idx->A)->bool`; `m2:(T)layout#(idx->A)->bool`;
                             `b1:real`; `b2:real`] THEN
        MP_TAC(ISPECL [`k:A ring`; `u:T->bool`; `m1:(T)layout#(idx->A)->bool`]
          TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS) THEN
        MP_TAC(ISPECL [`k:A ring`; `u:T->bool`; `m2:(T)layout#(idx->A)->bool`]
          TR_SCHANUEL_TENSOR_PRICE_EXTENSION_MENU_ON_FACTS) THEN
        REPEAT STRIP_TAC THEN
        UNDISCH_TAC `(x:(T)layout#(idx->A)) IN tr_schanuel_tensor_price_set_mul (k:A ring) m1 m2` THEN
        REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
        DISCH_THEN(X_CHOOSE_THEN `x1:(T)layout#(idx->A)` (X_CHOOSE_THEN `x2:(T)layout#(idx->A)`
          STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN
        TRANS_TAC REAL_LE_TRANS
         `(r:(T)layout#(idx->A)->real) x1 + r x2` THEN CONJ_TAC THENL
         [USE_THEN "r" (fun th -> REWRITE_TAC[th]) THEN
          MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_EXTENSION_AVG_MUL_LE THEN
          ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
          MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[]];
        ASM_MESON_TAC[IN_UNION; REAL_LE_MAX]];
      REWRITE_TAC[tr_tensor_tropical_consistent; tr_schanuel_tensor_price_menu_r] THEN
      MAP_EVERY X_GEN_TAC [`m1:(T)layout#(idx->A)->bool`; `m2:(T)layout#(idx->A)->bool`;
                           `b1:real`; `b2:real`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `A1:(S)layout#(idx->A)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))))
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_STRETCH_BOUND THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:((T)layout#(idx->A)->bool)->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "vL") (LABEL_TAC "vU")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:T->bool`; `v:((T)layout#(idx->A)->bool)->real`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_OF_TROPICAL) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_menu_ops] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(T)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:(T)layout#(idx->A)->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:(S)layout#(idx->A)` THEN STRIP_TAC THEN
    ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
     [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `{tr_schanuel_tensor_price_obj_map (k:A ring) (i:S->T) (x:(S)layout#(idx->A))}
                  IN tr_schanuel_tensor_price_menu_on k u` ASSUME_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO;
                   TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE; IMAGE_CLAUSES;
      TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE];
    X_GEN_TAC `x:(T)layout#(idx->A)` THEN STRIP_TAC THEN
    ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(T)layout#(idx->A)` THENL
     [ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ZERO] THEN
      SUBGOAL_THEN `(q:(T)layout#(idx->A)->real) (tr_schanuel_tensor_price_obj_zero k) = &0 /\
                    (p:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_obj_zero k) = &0`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO]; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_RZERO; SUM_0; REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `{x:(T)layout#(idx->A)} IN tr_schanuel_tensor_price_menu_on (k:A ring) u`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `tr_schanuel_tensor_price_price_pay (q:(T)layout#(idx->A)->real) {x:(T)layout#(idx->A)}` THEN
    CONJ_TAC THENL [REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE; REAL_LE_REFL];
                    ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP th
      (ASSUME `{x:(T)layout#(idx->A)} IN tr_schanuel_tensor_price_menu_on (k:A ring) u`))]) THEN
    ASM_SIMP_TAC[IN_SING; REAL_LE_REFL]]);;

let TR_SCHANUEL_TENSOR_PRICE_STRETCH = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (s:S->bool) (t:T->bool)
    (i:S->T) (f:T->S) (g:T->S) (r:real).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
        (!a. a IN s ==> i a IN t) /\
        (!b. b IN t ==> f b IN s /\ g b IN s) /\
        (!a. a IN s ==> f (i a) = a /\ g (i a) = a) /\
        &0 <= r /\ r <= &1
        ==> ?q. tr_schanuel_tensor_price_is_price k q /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET s
                     ==> q (tr_schanuel_tensor_price_obj_map k i x) = p x) /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET t
                     ==> q x <= (&1 - r) * p (tr_schanuel_tensor_price_obj_map k f x) +
                                r * p (tr_schanuel_tensor_price_obj_map k g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `s:S->bool`; `t:T->bool`;
                 `i:S->T`; `{T,F}`; `\b:bool. if b then (g:T->S) else f`;
                 `\b:bool. if b then (r:real) else &1 - r`]
    TR_SCHANUEL_TENSOR_PRICE_STRETCH_FINITE) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY; SUM_CLAUSES; IN_INSERT;
               NOT_IN_EMPTY; IMP_CONJ; FORALL_BOOL_THM] THEN
  ASM_SMT_TAC[]);;
