(* ========================================================================= *)
(* Restoring masks and probes on a four-site array (section 12.1 of the abc  *)
(* paper). Given an array at A, L, M, T, send masks from L to A and from M   *)
(* to T; at M insert a probe and send its row to T; at T apply a decoder     *)
(* depending on that mask. ABC_COST_RESTORE_ROUTE_RES: the routed array is a *)
(* restriction of the array times three wires.                               *)
(*                                                                           *)
(*   abc_cost_restore_quad a l m t alpha X Y delta  the layout with alpha at *)
(*                                                  a, X at l, Y at m, delta *)
(*                                                  at t                     *)
(*   abc_cost_restore_route k V H mx ly U P D       the routed array         *)
(*   ABC_COST_RESTORE_ROUTE_APPLY                   its values on codes      *)
(*   ABC_COST_RESTORE_ROUTE_RES                     the restriction          *)
(*                                                                           *)
(* Encoding (matrices as in ABC/abc_cost_probe_rank.ml).                     *)
(* - The index sets alpha X Y delta B V H d lab tag are formats (sets of     *)
(*   idx). Tuples are ixpair codes nested to the right: the route index      *)
(*   (((a, x, (i, j, y, kk), e), r), p, q) is                                *)
(*   ixpair (ixpair (ixpair a (ixpair x (ixpair (ixpair i (ixpair j          *)
(*   (ixpair y kk))) e))) r) (ixpair p q). The sites A, L, M, T are the      *)
(*   variables a l m t (T is a HOL constant); the mask maps are mx ly.       *)
(* - The coefficients are a ring k:A ring. The probes are                    *)
(*   P:idx->idx->idx->idx->A (P i j h kk) and the decoders are               *)
(*   D:idx->idx#idx->idx#idx->A (rows and columns HOL pairs of format        *)
(*   elements). The routed entry, the product of D e with the Kronecker      *)
(*   product of U (read as a matrix with rows v and columns p) and P i j,    *)
(*   taken at the row (q, r) and the column (p, kk), is written out as the   *)
(*   ring sum over (v,h) in V CROSS H of                                     *)
(*   D e (q,r) (v,h) * (U (p, x, (i, y), v) * P i j h kk).                   *)
(* - ABC_COST_RESTORE_ROUTE_RES: layouts need finite formats, so all ten     *)
(*   formats are FINITE. The typing of mx (from X to alpha), of ly (from Y   *)
(*   to delta) and of the entries of U, P, D (values in ring_carrier k on    *)
(*   the formats) is explicit.                                               *)
(* Arithmetic priority: num.                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_cost_restore_quad = new_definition
 `abc_cost_restore_quad (a:S) (l:S) (m:S) (t:S) (alpha:idx->bool)
                        (X:idx->bool) (Y:idx->bool) (delta:idx->bool) =
    tr_tensor_layout_prod (tr_tensor_layout_atom a alpha)
      (tr_tensor_layout_prod (tr_tensor_layout_atom l X)
         (tr_tensor_layout_prod (tr_tensor_layout_atom m Y)
            (tr_tensor_layout_atom t delta)))`;;

(* The route index: w = ixfst(ixfst z) is the quad index (a, x, tag, e)     *)
(* with tag = (i, j, y, kk); r = ixsnd(ixfst z); p, q = ixfst, ixsnd of     *)
(* ixsnd z.                                                                  *)

let abc_cost_restore_route = new_definition
 `abc_cost_restore_route (k:A ring) (V:idx->bool) (H:idx->bool)
      (mx:idx->idx) (ly:idx->idx) (U:idx->A) (P:idx->idx->idx->idx->A)
      (D:idx->idx#idx->idx#idx->A) =
    \z. if ixfst(ixfst(ixfst z)) = mx (ixfst(ixsnd(ixfst(ixfst z)))) /\
           ixsnd(ixsnd(ixsnd(ixfst(ixfst z)))) =
           ly (ixfst(ixsnd(ixsnd(ixfst(ixsnd(ixsnd(ixfst(ixfst z))))))))
        then ring_sum k (V CROSS H)
               (\vh. ring_mul k
                  (D (ixsnd(ixsnd(ixsnd(ixfst(ixfst z)))))
                     (ixsnd(ixsnd z),ixsnd(ixfst z)) vh)
                  (ring_mul k
                     (U (ixpair (ixfst(ixsnd z))
                          (ixpair (ixfst(ixsnd(ixfst(ixfst z))))
                            (ixpair
                              (ixpair
                                (ixfst(ixfst(ixsnd(ixsnd(ixfst(ixfst z))))))
                                (ixfst(ixsnd(ixsnd(ixfst(ixsnd(ixsnd
                                  (ixfst(ixfst z)))))))))
                              (FST vh)))))
                     (P (ixfst(ixfst(ixsnd(ixsnd(ixfst(ixfst z))))))
                        (ixfst(ixsnd(ixfst(ixsnd(ixsnd(ixfst(ixfst z)))))))
                        (SND vh)
                        (ixsnd(ixsnd(ixsnd(ixfst(ixsnd(ixsnd
                          (ixfst(ixfst z)))))))))))
        else ring_0 k`;;

let ABC_COST_RESTORE_ROUTE_APPLY = prove
 (`!(k:A ring) V H mx ly U P D a x i j y kk e r p q.
        abc_cost_restore_route k V H mx ly U P D
          (ixpair (ixpair (ixpair a (ixpair x
             (ixpair (ixpair i (ixpair j (ixpair y kk))) e))) r)
           (ixpair p q)) =
        if a = mx x /\ e = ly y
        then ring_sum k (V CROSS H)
               (\vh. ring_mul k (D e (q,r) vh)
                       (ring_mul k
                          (U (ixpair p
                               (ixpair x (ixpair (ixpair i y) (FST vh)))))
                          (P i j (SND vh) kk)))
        else ring_0 k`,
  REWRITE_TAC[abc_cost_restore_route; TR_BASIC_IXPAIR]);;

let ABC_COST_RESTORE_RING_SUM_CROSS_LEMMA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) f.
        FINITE s /\ FINITE t /\
        (!i j. i IN s /\ j IN t ==> f(i,j) IN ring_carrier r)
        ==> ring_sum r (s CROSS t) f =
            ring_sum r s (\i. ring_sum r t (\j. f(i,j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_SUM_PRODUCT; GSYM CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let ABC_COST_RESTORE_LOCAL_ALT_LEMMA = prove
 (`!(L:(S)layout) M f.
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> !s. tr_tensor_layout_rel L s x y
                       ==> tr_tensor_layout_rel M s (f x) (f y))
        ==> tr_tensor_layout_local L M f`,
  REWRITE_TAC[tr_tensor_layout_local] THEN MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let ABC_COST_RESTORE_AT_ALT_LEMMA = prove
 (`!(L:(S)layout) s (f:idx->A).
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> tr_tensor_layout_rel L s x y ==> f x = f y)
        ==> tr_tensor_layout_at L s f`,
  REWRITE_TAC[tr_tensor_layout_at] THEN MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let ABC_COST_RESTORE_FMT_ATOM_LEMMA = prove
 (`!(s:S) X. FINITE X ==> tr_tensor_layout_fmt (tr_tensor_layout_atom s X) = X`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM]);;

let ABC_COST_RESTORE_REL_ATOM_LEMMA = prove
 (`!(s:S) X t x y.
        FINITE X
        ==> (tr_tensor_layout_rel (tr_tensor_layout_atom s X) t x y <=>
             x IN X /\ y IN X /\ (t = s ==> x = y))`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM]);;

let ABC_COST_RESTORE_FMT_PROD_LEMMA = prove
 (`!(L:(S)layout) M.
        tr_tensor_layout_fmt (tr_tensor_layout_prod L M) =
        ixprod (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M)`,
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD]);;

let ABC_COST_RESTORE_ROUTE_INNER_LEMMA = prove
 (`!(k:A ring) (H:B->bool) h u dd pp.
        FINITE H /\ h IN H /\ u IN ring_carrier k /\ dd IN ring_carrier k /\
        (!y. y IN H ==> pp y IN ring_carrier k)
        ==> ring_sum k H
              (\y'. ring_mul k
                      (ring_mul k (ring_mul k (ring_mul k u (ring_1 k)) (ring_1 k))
                         (if y' = h then ring_1 k else ring_0 k))
                      (ring_mul k dd (pp y'))) =
            ring_mul k dd (ring_mul k u (pp h))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (H:B->bool)
      (\y'. if y' = h then ring_mul k dd (ring_mul k u ((pp:B->A) h))
            else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y':B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_mul r (ring_mul r (ring_mul r u (ring_1 r)) (ring_1 r))
                      (ring_1 r)) (ring_mul r d p) =
        ring_mul r d (ring_mul r u p):A`);
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_mul r (ring_mul r (ring_mul r u (ring_1 r)) (ring_1 r))
                      (ring_0 r)) (ring_mul r d p) = ring_0 r:A`)] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

let ABC_COST_RESTORE_ROUTE_RES = prove
 (`!(k:A ring) (a:S) (l:S) (m:S) (t:S)
    (alpha:idx->bool) (X:idx->bool) (Y:idx->bool) (delta:idx->bool)
    (B:idx->bool) (V:idx->bool) (H:idx->bool) (d:idx->bool)
    (lab:idx->bool) (tag:idx->bool) mx ly U P D.
        FINITE alpha /\ FINITE X /\ FINITE Y /\ FINITE delta /\
        FINITE B /\ FINITE V /\ FINITE H /\ FINITE d /\
        FINITE lab /\ FINITE tag /\
        (!x. x IN X ==> mx x IN alpha) /\
        (!y. y IN Y ==> ly y IN delta) /\
        (!w. w IN ixprod B (ixprod X (ixprod (ixprod lab Y) V))
             ==> U w IN ring_carrier k) /\
        (!i j h kk. i IN lab /\ j IN tag /\ h IN H /\ kk IN d
                    ==> P i j h kk IN ring_carrier k) /\
        (!e q h v h'. e IN delta /\ q IN B /\ h IN H /\ v IN V /\ h' IN H
                      ==> D e (q,h) (v,h') IN ring_carrier k)
        ==> tr_tensor_layout_res k
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod
                    (tr_tensor_layout_prod
                       (abc_cost_restore_quad a l m t B X (ixprod lab Y) V)
                       (tr_tensor_layout_wire a l alpha))
                    (tr_tensor_layout_wire m t delta))
                 (tr_tensor_layout_wire m t H))
              (tr_tensor_tmul k
                 (tr_tensor_tmul k (tr_tensor_tmul k U (tr_tensor_wire k))
                    (tr_tensor_wire k))
                 (tr_tensor_wire k))
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod
                    (abc_cost_restore_quad a l m t alpha X
                       (ixprod lab (ixprod tag (ixprod Y d))) delta)
                    (tr_tensor_layout_atom t H))
                 (tr_tensor_layout_wire a t B))
              (abc_cost_restore_route k V H mx ly U P D)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(ixprod lab (ixprod tag
                  (ixprod Y d))) /\
    FINITE(ixprod V H) /\
    FINITE(ixprod lab Y)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\y. ring_sum (k:A ring) (tr_tensor_layout_fmt
      (tr_tensor_layout_prod (tr_tensor_layout_atom (t:S) (ixprod (V:idx->bool)
      (H:idx->bool))) (tr_tensor_layout_atom (m:S) H))) (\z. ring_mul k
      ((tr_tensor_tmul k (tr_tensor_tmul k (tr_tensor_tmul k (U:idx->A)
      (tr_tensor_wire k)) (tr_tensor_wire k)) (tr_tensor_wire k)) ((\w. ixpair
      (ixpair (ixpair (ixpair (ixfst(ixsnd(ixfst(w)))) (ixpair
      (ixfst(ixsnd(ixfst(ixfst(ixfst(w)))))) (ixpair (ixpair
      (ixfst(ixfst(ixsnd(ixsnd(ixfst(ixfst(ixfst(w))))))))
      (ixfst(ixsnd(ixsnd(ixfst(ixsnd(ixsnd(ixfst(ixfst(ixfst(w)))))))))))
      (ixfst(ixfst(ixsnd(w))))))) (ixpair (ixfst(ixfst(ixfst(ixfst(w)))))
      ((mx:idx->idx) (ixfst(ixsnd(ixfst(ixfst(ixfst(w))))))))) (ixpair
      ((ly:idx->idx)
      (ixfst(ixsnd(ixsnd(ixfst(ixsnd(ixsnd(ixfst(ixfst(ixfst(w)))))))))))
      (ixsnd(ixsnd(ixsnd(ixfst(ixfst(ixfst(w))))))))) (ixpair (ixsnd(ixsnd(w)))
      (ixsnd(ixfst(ixsnd(w)))))) (ixpair y z))) ((\w. ring_mul k
      ((D:idx->idx#idx->idx#idx->A)
      (ixsnd(ixsnd(ixsnd(ixfst(ixfst(ixfst(w)))))))
      ((ixsnd(ixsnd(ixfst(w)))),(ixsnd(ixfst(ixfst(w)))))
      ((ixfst(ixfst(ixsnd(w)))),(ixsnd(ixfst(ixsnd(w))))))
      ((P:idx->idx->idx->idx->A)
      (ixfst(ixfst(ixsnd(ixsnd(ixfst(ixfst(ixfst(w))))))))
      (ixfst(ixsnd(ixfst(ixsnd(ixsnd(ixfst(ixfst(ixfst(w)))))))))
      (ixsnd(ixsnd(w)))
      (ixsnd(ixsnd(ixsnd(ixfst(ixsnd(ixsnd(ixfst(ixfst(ixfst(w))))))))))))
      (ixpair y z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_PULL_CONTRACT THEN REPEAT CONJ_TAC;
    ALL_TAC] THENL
   [ASM_SIMP_TAC[abc_cost_restore_quad; tr_tensor_layout_wire; ABC_COST_RESTORE_FMT_PROD_LEMMA;
      ABC_COST_RESTORE_FMT_ATOM_LEMMA] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    REWRITE_TAC[tr_tensor_tmul; tr_tensor_wire; TR_BASIC_IXPAIR] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_COND_01; TR_BASIC_IXPAIR_IN_IXPROD];
    MATCH_MP_TAC ABC_COST_RESTORE_LOCAL_ALT_LEMMA THEN
    ASM_SIMP_TAC[abc_cost_restore_quad; tr_tensor_layout_wire; ABC_COST_RESTORE_FMT_PROD_LEMMA;
      ABC_COST_RESTORE_FMT_ATOM_LEMMA] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_REL_PROD_PAIR] THEN
    ASM_SIMP_TAC[ABC_COST_RESTORE_REL_ATOM_LEMMA; TR_BASIC_IXPAIR_IN_IXPROD;
                 TR_BASIC_IXPAIR];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THENL
     [EXISTS_TAC `t:S`; EXISTS_TAC `m:S`] THEN
    CONJ_TAC THEN
    TRY(MATCH_MP_TAC ABC_COST_RESTORE_AT_ALT_LEMMA) THEN
    ASM_SIMP_TAC[abc_cost_restore_quad; tr_tensor_layout_wire; ABC_COST_RESTORE_FMT_PROD_LEMMA;
      ABC_COST_RESTORE_FMT_ATOM_LEMMA] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_REL_PROD_PAIR] THEN
    ASM_SIMP_TAC[ABC_COST_RESTORE_REL_ATOM_LEMMA; TR_BASIC_IXPAIR];
    REWRITE_TAC[abc_cost_restore_quad; tr_tensor_layout_wire] THEN
    ASM_SIMP_TAC[ABC_COST_RESTORE_FMT_PROD_LEMMA;
                 ABC_COST_RESTORE_FMT_ATOM_LEMMA] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
     [`a0:idx`; `x0:idx`; `i0:idx`; `j0:idx`; `y0:idx`; `kk0:idx`; `e0:idx`;
      `r0:idx`; `p0:idx`; `q0:idx`] THEN
    REWRITE_TAC[ABC_COST_RESTORE_ROUTE_APPLY; TR_BASIC_IXPAIR;
                tr_tensor_tmul; tr_tensor_wire] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
      lhand o snd) THEN
    ANTS_TAC THENL
     [(REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                 TR_BASIC_IXPAIR] THEN
     REPEAT STRIP_TAC THEN
     REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
     ASM_SIMP_TAC[TR_TENSOR_LAYOUT_COND_01; TR_BASIC_IXPAIR_IN_IXPROD]); DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN
    ASM_CASES_TAC `a0 = (mx:idx->idx) x0 /\ e0 = (ly:idx->idx) y0` THENL
     [FIRST_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
        ABC_COST_RESTORE_RING_SUM_CROSS_LEMMA o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_MUL; TR_BASIC_IXPAIR_IN_IXPROD];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:idx` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[ABC_COST_RESTORE_ROUTE_INNER_LEMMA;
        TR_BASIC_IXPAIR_IN_IXPROD];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `v:idx` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `h:idx` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `h':idx` THEN STRIP_TAC THEN
    ASM_CASES_TAC `a0 = (mx:idx->idx) x0` THENL
     [SUBGOAL_THEN `~((ly:idx->idx) y0 = e0)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_mul r (ring_mul r (ring_mul r u w1) (ring_0 r)) w3)
                   (ring_mul r d p) = ring_0 r:A`);
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_mul r (ring_mul r (ring_mul r u (ring_0 r)) w2) w3)
                   (ring_mul r d p) = ring_0 r:A`)] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_COND_01; TR_BASIC_IXPAIR_IN_IXPROD]]);;
