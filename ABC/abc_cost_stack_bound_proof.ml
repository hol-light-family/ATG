(* ========================================================================= *)
(* Uniform bounds for stacks (abstract form, section 11). For a stack with   *)
(* one copied mask the price is at most the benchmark; if moreover it        *)
(* contains a full block and the placements have a mirror, the price is at   *)
(* least the benchmark minus twice the fee change from the zero placement    *)
(* and the log probe aspect ratio (midpoint convexity of the price in the    *)
(* placement).                                                               *)
(*                                                                           *)
(*   ABC_COST_STACK_BOUND_STACK_BOUND    the upper and the lower bound       *)
(*                                                                           *)
(* Encoding (ABC/abc_cost_stack_bound_spec.ml, Tensor/rh_price_defs.ml).     *)
(* - The specification is the statement of ABC_COST_STACK_BOUND_STACK_BOUND  *)
(*   (no constant): it is polymorphic in the type of the field and the       *)
(*   index sets are formats (sets of idx). The price P comes with            *)
(*   rh_plane_price k (rh_triv_av k) P; the sites are a l m t, the mirror    *)
(*   sites l' m' l0 m0.                                                      *)
(* - Hypotheses: alpha, D, delta, R finite and nonempty, V finite; in the    *)
(*   lower bound E finite and C finite and nonempty. The typing of z         *)
(*   (values in ring_carrier k on the shape), of mask (from D into alpha)    *)
(*   and of out (from E into delta) is explicit. The logarithms of the       *)
(*   numbers of elements of R and C (nonempty) are log;                      *)
(*   abc_cost_stack_bound_fee and abc_cost_stack_bound_benchmark of          *)
(*   ABC/abc_cost_stack_bound_spec.ml use lib_rlog (Tensor/lib_real_log.ml). *)
(* - The lemmas are ABC_COST_STACK_BOUND_PROOF_..._LEMMA, among them         *)
(*   _VAL_WIRE_LEMMA, _UPPER_LEMMA, _VAL_INJ_LEMMA, _RETRIEVE_LEMMA,         *)
(*   _FLAT_LEMMA, _EXTRACT_LEMMA and _CONVEX_LEMMA (from                     *)
(*   RH_PRICE_CONVEX_ON_REAL of Tensor/rh_price_joint_convex.ml). The tensor *)
(*   with the entries of e on matching masks is an explicit lambda in their  *)
(*   statements, with its layout written out, and the second factors of the  *)
(*   bijections of balanced masks are the sets KI, KJ. The contractions use  *)
(*   RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT.                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_stack_bound_spec.ml";;
needs "Tensor/rh_price_joint_convex.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_STACK_BOUND_PROOF_LOCAL_ALT_LEMMA = prove
 (`!(L:(S)layout) M f.
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> !s. tr_tensor_layout_rel L s x y
                       ==> tr_tensor_layout_rel M s (f x) (f y))
        ==> tr_tensor_layout_local L M f`,
  REWRITE_TAC[tr_tensor_layout_local] THEN MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let ABC_COST_STACK_BOUND_PROOF_AT_ALT_LEMMA = prove
 (`!(L:(S)layout) s (f:idx->A).
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> tr_tensor_layout_rel L s x y ==> f x = f y)
        ==> tr_tensor_layout_at L s f`,
  REWRITE_TAC[tr_tensor_layout_at] THEN MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let ABC_COST_STACK_BOUND_PROOF_FMT_ATOM_LEMMA = prove
 (`!(s:S) X. FINITE X ==> tr_tensor_layout_fmt (tr_tensor_layout_atom s X) = X`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM]);;

let ABC_COST_STACK_BOUND_PROOF_REL_ATOM_LEMMA = prove
 (`!(s:S) X t x y.
        FINITE X
        ==> (tr_tensor_layout_rel (tr_tensor_layout_atom s X) t x y <=>
             x IN X /\ y IN X /\ (t = s ==> x = y))`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM]);;

let ABC_COST_STACK_BOUND_PROOF_FMT_PROD_LEMMA = prove
 (`!(L:(S)layout) M.
        tr_tensor_layout_fmt (tr_tensor_layout_prod L M) =
        ixprod (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M)`,
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD]);;

(* Unfolds product and atom formats; splits quantifiers over product formats. *)
let ABC_COST_STACK_BOUND_PROOF_FMT_TAC =
  ASM_SIMP_TAC[ABC_COST_STACK_BOUND_PROOF_FMT_PROD_LEMMA;
               ABC_COST_STACK_BOUND_PROOF_FMT_ATOM_LEMMA] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD];;

let ABC_COST_STACK_BOUND_PROOF_VAL_WIRE_LEMMA = prove
 (`!(k:A ring) v (P:plane_price)
    (a:real^2) (b:real^2) X.
        rh_plane_price k v P /\ FINITE X /\ ~(X = {})
        ==> P (tr_tensor_layout_wire a b X) (tr_tensor_wire k) =
            SOME(dist(a,b) * log(&(CARD X)))`,
  ASM_SMT_TAC[rh_plane_price; RH_PRICE_VAL_WIRE; TR_TENSOR_FLAT_CAP_WIDTH_PAIR]);;

let ABC_COST_STACK_BOUND_PROOF_WIRE_CARRIER_LEMMA = prove
 (`!(k:A ring) x. tr_tensor_wire k x IN ring_carrier k`,
  ASM_SMT_TAC[tr_tensor_wire; RING_0; RING_1]);;

let ABC_COST_STACK_BOUND_PROOF_TMUL_CARRIER_LEMMA = prove
 (`!(k:A ring) TT U.
        (!x. TT x IN ring_carrier k) /\ (!x. U x IN ring_carrier k)
        ==> !x. tr_tensor_tmul k TT U x IN ring_carrier k`,
  SIMP_TAC[tr_tensor_tmul; RING_MUL]);;

let ABC_COST_STACK_BOUND_PROOF_VAL_TMUL_LEMMA = prove
 (`!(k:A ring) v (P:flex_price) L M TT U.
        rh_flex_price k v P /\
        (!x. TT x IN ring_carrier k) /\ (!y. U y IN ring_carrier k)
        ==> P (tr_tensor_layout_prod L M) (tr_tensor_tmul k TT U) =
            rh_bot_add (P L TT) (P M U)`,
  SIMP_TAC[RH_FLEX_PRICE_VAL_TMUL]);;

let ABC_COST_STACK_BOUND_PROOF_WIRES_LEMMA = prove
 (`!(k:A ring) v (P:plane_price)
    (a:real^2) (l:real^2) (m:real^2) (t:real^2) alpha D delta R.
        rh_plane_price k v P /\
        FINITE alpha /\ ~(alpha = {}) /\ FINITE D /\ ~(D = {}) /\
        FINITE delta /\ ~(delta = {}) /\ FINITE R /\ ~(R = {})
        ==> P (tr_tensor_layout_prod
                 (tr_tensor_layout_prod
                    (tr_tensor_layout_prod (tr_tensor_layout_wire a l alpha)
                                           (tr_tensor_layout_wire l m D))
                    (tr_tensor_layout_wire m t delta))
                 (tr_tensor_layout_wire m t R))
              (tr_tensor_tmul k
                 (tr_tensor_tmul k
                    (tr_tensor_tmul k (tr_tensor_wire k) (tr_tensor_wire k))
                    (tr_tensor_wire k))
                 (tr_tensor_wire k)) =
            SOME(abc_cost_stack_bound_benchmark a l m t alpha D delta R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
              REWRITE_RULE[rh_plane_price]) THEN
  ASM_SIMP_TAC[ABC_COST_STACK_BOUND_PROOF_VAL_TMUL_LEMMA;
    ABC_COST_STACK_BOUND_PROOF_TMUL_CARRIER_LEMMA;
    ABC_COST_STACK_BOUND_PROOF_WIRE_CARRIER_LEMMA;
    ABC_COST_STACK_BOUND_PROOF_VAL_WIRE_LEMMA; rh_bot_add;
    abc_cost_stack_bound_benchmark; abc_cost_stack_bound_fee; LIB_RLOG_NUM;
    CARD_EQ_0; option_INJ] THEN REAL_ARITH_TAC);;

(* Locality of a reindexing map between products of atoms, or that a factor  *)
(* only reads the legs at one site: the introduction rule, the formats, the  *)
(* relations of the atoms.                                                   *)
let ABC_COST_STACK_BOUND_PROOF_REL_TAC =
  (MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_LOCAL_ALT_LEMMA ORELSE
   MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_AT_ALT_LEMMA) THEN
  REWRITE_TAC[abc_cost_stack_bound_layout; tr_tensor_layout_wire] THEN
  ABC_COST_STACK_BOUND_PROOF_FMT_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_REL_PROD_PAIR;
    ABC_COST_STACK_BOUND_PROOF_REL_ATOM_LEMMA];;

let ABC_COST_STACK_BOUND_PROOF_UPPER_LEMMA = prove
 (`!(k:A ring) (P:plane_price)
    (a:real^2) (l:real^2) (m:real^2) (t:real^2)
    (alpha:idx->bool) (D:idx->bool) (V:idx->bool) (delta:idx->bool)
    (R:idx->bool) (z:idx->A) (mask:idx->idx).
        rh_plane_price k (rh_triv_av k) P /\
        FINITE alpha /\ ~(alpha = {}) /\ FINITE D /\ ~(D = {}) /\
        FINITE V /\ FINITE delta /\ ~(delta = {}) /\ FINITE R /\ ~(R = {}) /\
        (!q. q IN abc_cost_stack_bound_shape alpha D V delta R
             ==> z q IN ring_carrier k) /\
        (!x. x IN D ==> mask x IN alpha) /\
        abc_cost_stack_bound_copied k alpha D V delta R z mask
        ==> rh_bot_le
              (P (abc_cost_stack_bound_layout a l m t alpha D V delta R) z)
              (SOME(abc_cost_stack_bound_benchmark a l m t alpha D delta R))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
              REWRITE_RULE[rh_plane_price]) THEN
  ASM_SIMP_TAC[GSYM ABC_COST_STACK_BOUND_PROOF_WIRES_LEMMA] THEN
  SUBGOAL_THEN
   `FINITE(ixprod D (ixprod delta R))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `rh_triv_av (k:A ring)`;
    `tr_tensor_layout_atom (m:real^2) (ixprod D (ixprod delta R))`;
    `\w. ixpair (ixpair (ixpair (ixpair (ixfst(ixfst(ixfst w)))
                                        (mask
                                           (ixfst(ixsnd(ixfst(ixfst w))))))
                                (ixpair (ixfst(ixsnd(ixfst(ixfst w))))
                                        (ixfst(ixsnd w))))
                        (ixpair (ixfst(ixsnd(ixsnd w)))
                                (ixsnd(ixsnd(ixsnd(ixfst(ixfst w)))))))
                (ixpair (ixsnd(ixsnd(ixsnd w))) (ixsnd(ixfst w)))`;
    `\w. (z:idx->A)
           (ixpair (ixpair ((mask:idx->idx) (ixfst(ixsnd w)))
                           (ixpair (ixfst(ixsnd w))
                                   (ixpair (ixfst(ixsnd(ixsnd(ixfst(ixfst w)))))
                                           (ixfst(ixsnd(ixsnd w))))))
                   (ixsnd(ixsnd(ixsnd w))))`] THEN
  ASM_REWRITE_TAC[RH_TRIV_AV_LE_ONE] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[ABC_COST_STACK_BOUND_PROOF_TMUL_CARRIER_LEMMA;
             ABC_COST_STACK_BOUND_PROOF_WIRE_CARRIER_LEMMA];
    ABC_COST_STACK_BOUND_PROOF_REL_TAC;
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `m:real^2` THEN
    CONJ_TAC THENL
     [ABC_COST_STACK_BOUND_PROOF_REL_TAC;
      REWRITE_TAC[abc_cost_stack_bound_layout] THEN
      ABC_COST_STACK_BOUND_PROOF_FMT_TAC THEN
      ASM_SMT_TAC[TR_BASIC_IXPAIR; abc_cost_stack_bound_shape;
        TR_BASIC_IXPAIR_IN_IXPROD]];
    ALL_TAC] THEN
  REWRITE_TAC[abc_cost_stack_bound_layout] THEN
  ABC_COST_STACK_BOUND_PROOF_FMT_TAC THEN
  MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
   [`a0:idx`; `x0:idx`; `v0:idx`; `b0:idx`; `i0:idx`] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; tr_tensor_tmul; tr_tensor_wire] THEN
  ASM_CASES_TAC `a0 = (mask:idx->idx) x0` THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) (ixprod D (ixprod delta R))
        (\w. if w = ixpair x0 (ixpair b0 i0)
             then (z:idx->A) (ixpair (ixpair ((mask:idx->idx) x0)
                                       (ixpair x0 (ixpair v0 b0))) i0)
             else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; TR_BASIC_IXPAIR_IN_IXPROD;
        abc_cost_stack_bound_shape];
      MATCH_MP_TAC RING_SUM_EQ THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
      ASM_SMT_TAC[TR_BASIC_IXPAIR; abc_cost_stack_bound_shape;
        TR_BASIC_IXPAIR_IN_IXPROD; RING_MUL_LID; RING_1; RING_MUL_LZERO; RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:idx->A) (ixpair (ixpair a0 (ixpair x0 (ixpair v0 b0))) i0) = ring_0 k`
  SUBST1_TAC THENL [ASM_SMT_TAC[abc_cost_stack_bound_copied]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  ASM_SIMP_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
    TR_BASIC_IXPAIR; abc_cost_stack_bound_shape; TR_BASIC_IXPAIR_IN_IXPROD;
    RING_MUL_LZERO; TR_TENSOR_LAYOUT_COND_01]);;

let ABC_COST_STACK_BOUND_PROOF_VAL_INJ_LEMMA = prove
 (`!(k:A ring) (P:plane_price) (a:real^2) (t:real^2)
    (D:idx->bool) (E:idx->bool) (e:idx->idx->A).
        rh_plane_price k (rh_triv_av k) P /\
        FINITE D /\ ~(D = {}) /\ FINITE E /\
        (!y x. y IN E /\ x IN D ==> e y x IN ring_carrier k) /\
        abc_cost_stack_bound_has_left_inv k E D e
        ==> rh_bot_le (SOME(dist(a,t) * log(&(CARD D))))
              (P (tr_tensor_layout_prod (tr_tensor_layout_atom a D)
                                        (tr_tensor_layout_atom t E))
                 (\w. e (ixsnd w) (ixfst w)))`,
  REWRITE_TAC[abc_cost_stack_bound_has_left_inv] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
              REWRITE_RULE[rh_plane_price]) THEN
  ASM_SIMP_TAC[GSYM ABC_COST_STACK_BOUND_PROOF_VAL_WIRE_LEMMA] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `rh_triv_av (k:A ring)`;
    `tr_tensor_layout_atom (t:real^2) (E:idx->bool)`;
    `\w. ixpair (ixfst(ixfst w)) (ixsnd w)`;
    `\w. (q:idx->idx->A) (ixsnd(ixfst w)) (ixsnd w)`] THEN
  ASM_REWRITE_TAC[RH_TRIV_AV_LE_ONE; tr_tensor_layout_wire] THEN
  ASM_SIMP_TAC[ABC_COST_STACK_BOUND_PROOF_FMT_PROD_LEMMA;
               ABC_COST_STACK_BOUND_PROOF_FMT_ATOM_LEMMA] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    ABC_COST_STACK_BOUND_PROOF_REL_TAC;
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `t:real^2` THEN
    CONJ_TAC THENL
     [ABC_COST_STACK_BOUND_PROOF_REL_TAC;
      ABC_COST_STACK_BOUND_PROOF_FMT_TAC THEN
      ASM_SMT_TAC[TR_BASIC_IXPAIR; IN_RMATRIX]];
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; tr_tensor_wire] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `x':idx`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) E (\i. ring_mul k ((q:idx->idx->A) x' i)
                                    ((e:idx->idx->A) i x))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`x':idx`; `x:idx`] o
                    REWRITE_RULE[FUN_EQ_THM] o check (is_eq o concl)) THEN
      ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT];
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_SYM; IN_RMATRIX]]]);;

let ABC_COST_STACK_BOUND_PROOF_PAIR_EXT_LEMMA = prove
 (`!p q:A#B. FST p = FST q /\ SND p = SND q ==> p = q`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let ABC_COST_STACK_BOUND_PROOF_BIJ_LEMMA = prove
 (`!(ei:idx->idx#idx) D alpha (KI:idx->bool) mask.
        BIJ ei D (alpha CROSS KI) /\ (!x. x IN D ==> FST(ei x) = mask x)
        ==> (!x. x IN D ==> mask x IN alpha /\ SND(ei x) IN KI) /\
            (!x u. x IN D /\ u IN D /\ mask x = mask u /\
                   SND(ei x) = SND(ei u) ==> x = u)`,
  ASM_SMT_TAC[BIJ; INJ; IN_CROSS_FST_SND]);;

let ABC_COST_STACK_BOUND_PROOF_VAL_TMUL3_LEMMA = prove
 (`!(k:A ring) v (P:flex_price) L1 L2 L3 T1 T2 T3.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L1 ==> T1 x IN ring_carrier k) /\
        (!x. T2 x IN ring_carrier k) /\ (!x. T3 x IN ring_carrier k)
        ==> rh_bot_add (rh_bot_add (P L1 T1) (P L2 T2)) (P L3 T3) =
            P (tr_tensor_layout_prod (tr_tensor_layout_prod L1 L2) L3)
              (tr_tensor_tmul k (tr_tensor_tmul k T1 T2) T3)`,
  ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_TMUL; ABC_COST_STACK_BOUND_PROOF_FMT_PROD_LEMMA;
               TR_BASIC_FORALL_IN_IXPROD; tr_tensor_tmul; TR_BASIC_IXPAIR;
               RING_MUL]);;

let ABC_COST_STACK_BOUND_PROOF_RETRIEVE_LEMMA = prove
 (`!(k:A ring) (P:plane_price)
    (a:real^2) (l:real^2) (m:real^2) (t:real^2)
    (alpha:idx->bool) (D:idx->bool) (E:idx->bool) (delta:idx->bool)
    (mask:idx->idx) (out:idx->idx) (e:idx->idx->A)
    (KI:idx->bool) (KJ:idx->bool) (ei:idx->idx#idx) (ej:idx->idx#idx).
        rh_plane_price k (rh_triv_av k) P /\
        FINITE alpha /\ FINITE D /\ FINITE E /\ FINITE delta /\
        FINITE KI /\ ~(KI = {}) /\ FINITE KJ /\ ~(KJ = {}) /\
        (!y x. y IN E /\ x IN D ==> e y x IN ring_carrier k) /\
        BIJ ei D (alpha CROSS KI) /\ (!x. x IN D ==> FST(ei x) = mask x) /\
        BIJ ej E (delta CROSS KJ) /\ (!y. y IN E ==> FST(ej y) = out y)
        ==> rh_bot_le
              (P (tr_tensor_layout_prod (tr_tensor_layout_atom a D)
                                        (tr_tensor_layout_atom t E))
                 (\w. e (ixsnd w) (ixfst w)))
              (rh_bot_add
                 (rh_bot_add
                    (P (tr_tensor_layout_prod (tr_tensor_layout_atom a alpha)
                          (tr_tensor_layout_prod (tr_tensor_layout_atom l D)
                             (tr_tensor_layout_prod (tr_tensor_layout_atom m E)
                                (tr_tensor_layout_atom t delta))))
                       (\w. if ixfst w = mask (ixfst(ixsnd w)) /\
                               ixsnd(ixsnd(ixsnd w)) =
                               out (ixfst(ixsnd(ixsnd w)))
                            then e (ixfst(ixsnd(ixsnd w))) (ixfst(ixsnd w))
                            else ring_0 k))
                    (SOME(dist(a,l) * log(&(CARD KI)))))
                 (SOME(dist(m,t) * log(&(CARD KJ)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
               REWRITE_RULE[rh_plane_price]) THEN
   MP_TAC(SPEC_ALL ABC_COST_STACK_BOUND_PROOF_BIJ_LEMMA) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
   MP_TAC(ISPECL [`ej:idx->idx#idx`; `E:idx->bool`; `delta:idx->bool`;
                  `KJ:idx->bool`; `out:idx->idx`]
          ABC_COST_STACK_BOUND_PROOF_BIJ_LEMMA) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
   ASM_SIMP_TAC[GSYM ABC_COST_STACK_BOUND_PROOF_VAL_WIRE_LEMMA] THEN
  SUBGOAL_THEN
    `!w. w IN tr_tensor_layout_fmt
               (tr_tensor_layout_prod (tr_tensor_layout_atom (a:real^2) alpha)
                  (tr_tensor_layout_prod (tr_tensor_layout_atom (l:real^2) D)
                     (tr_tensor_layout_prod (tr_tensor_layout_atom (m:real^2) E)
                        (tr_tensor_layout_atom (t:real^2) delta))))
         ==> (\w. if ixfst w = (mask:idx->idx) (ixfst(ixsnd w)) /\
                     ixsnd(ixsnd(ixsnd w)) = (out:idx->idx) (ixfst(ixsnd(ixsnd w)))
                  then (e:idx->idx->A) (ixfst(ixsnd(ixsnd w))) (ixfst(ixsnd w))
                  else ring_0 k) w IN ring_carrier k`
   ASSUME_TAC THENL
    [ABC_COST_STACK_BOUND_PROOF_FMT_TAC THEN
     ASM_SMT_TAC[TR_BASIC_IXPAIR; RING_0];
     ALL_TAC] THEN
   ASM_SIMP_TAC[ABC_COST_STACK_BOUND_PROOF_VAL_TMUL3_LEMMA;
                ABC_COST_STACK_BOUND_PROOF_WIRE_CARRIER_LEMMA] THEN
  TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN
   MAP_EVERY EXISTS_TAC
    [`tr_tensor_layout_prod (tr_tensor_layout_atom (l:real^2) D)
                            (tr_tensor_layout_atom (m:real^2) E)`;
     `\w. ixpair (ixpair (ixpair ((mask:idx->idx) (ixfst(ixfst w)))
                                 (ixpair (ixfst(ixsnd w))
                                    (ixpair (ixsnd(ixsnd w))
                                       ((out:idx->idx) (ixsnd(ixfst w))))))
                         (ixpair (SND((ei:idx->idx#idx) (ixfst(ixfst w))))
                                 (SND(ei (ixfst(ixsnd w))))))
                 (ixpair (SND((ej:idx->idx#idx) (ixsnd(ixsnd w))))
                         (SND(ej (ixsnd(ixfst w)))))`;
     `\w:idx. ring_1 (k:A ring)`] THEN
   ASM_REWRITE_TAC[RH_TRIV_AV_LE_ONE; tr_tensor_layout_wire] THEN
   ASM_SIMP_TAC[ABC_COST_STACK_BOUND_PROOF_FMT_PROD_LEMMA;
                ABC_COST_STACK_BOUND_PROOF_FMT_ATOM_LEMMA] THEN
   REPEAT CONJ_TAC THENL
   [(REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
               tr_tensor_tmul; TR_BASIC_IXPAIR] THEN
   REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
   REWRITE_TAC[ABC_COST_STACK_BOUND_PROOF_WIRE_CARRIER_LEMMA] THEN
   COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]);
    ABC_COST_STACK_BOUND_PROOF_REL_TAC;
    (MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONST THEN REWRITE_TAC[RING_1]);
    (REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; tr_tensor_tmul;
               tr_tensor_wire] THEN
   MAP_EVERY X_GEN_TAC [`x0:idx`; `y0:idx`] THEN STRIP_TAC) THEN
    (TRANS_TAC EQ_TRANS
    `ring_sum (k:A ring) (ixprod D E)
       (\w. if w = ixpair x0 y0 then (e:idx->idx->A) y0 x0 else ring_0 k)` THEN
   CONJ_TAC THENL
    [ASM_SIMP_TAC[RING_SUM_DELTA; TR_BASIC_IXPAIR_IN_IXPROD];
     ALL_TAC] THEN
   MATCH_MP_TAC RING_SUM_EQ THEN
   REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
   MAP_EVERY X_GEN_TAC [`u0:idx`; `v0:idx`] THEN STRIP_TAC THEN
   SUBGOAL_THEN `(e:idx->idx->A) v0 u0 IN ring_carrier k` MP_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
   ASM_CASES_TAC `(u0:idx) = x0 /\ (v0:idx) = y0` THENL
    [ASM_SIMP_TAC[RING_MUL_RID];
     ASM_REWRITE_TAC[]] THEN
   SUBGOAL_THEN
    `~((mask:idx->idx) x0 = mask u0 /\ (out:idx->idx) y0 = out v0 /\
       SND((ei:idx->idx#idx) x0) = SND(ei u0) /\
       SND((ej:idx->idx#idx) v0) = SND(ej y0))`
   MP_TAC THENL
    [ASM_SMT_TAC[ABC_COST_STACK_BOUND_PROOF_BIJ_LEMMA]; ALL_TAC] THEN
   REPEAT COND_CASES_TAC THEN
   ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; RING_0])]);;

let ABC_COST_STACK_BOUND_PROOF_BIJ_CARD_LEMMA = prove
 (`!(f:A->B) s t. FINITE s /\ BIJ f s t ==> CARD t = CARD s`,
  MESON_TAC[RH_PRICE_MOVEMENT_BIJ_CARD_LEMMA]);;

let ABC_COST_STACK_BOUND_PROOF_LOG_CARD_LEMMA = prove
 (`!(ei:idx->idx#idx) D alpha (KI:idx->bool).
        FINITE D /\ FINITE alpha /\ ~(alpha = {}) /\ FINITE KI /\
        ~(KI = {}) /\ BIJ ei D (alpha CROSS KI)
        ==> log(&(CARD D)) = log(&(CARD alpha)) + log(&(CARD KI))`,
  ASM_SMT_TAC[ABC_COST_STACK_BOUND_PROOF_BIJ_CARD_LEMMA; CARD_CROSS;
    REAL_OF_NUM_MUL; LOG_MUL; CARD_EQ_0]);;
let ABC_COST_STACK_BOUND_PROOF_CHAIN_LEMMA = prove
 (`!(u:real option) (c:real option) y x1 x2 f.
        rh_bot_le (SOME y) u /\
        rh_bot_le u (rh_bot_add (rh_bot_add c (SOME x1)) (SOME x2)) /\
        f + x1 + x2 = y
        ==> rh_bot_le (SOME f) c`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; rh_bot_add] THEN
  REAL_ARITH_TAC);;
let ABC_COST_STACK_BOUND_PROOF_FLAT_LEMMA = prove
 (`!(k:A ring) (P:plane_price)
    (a:real^2) (l:real^2) (m:real^2) (t:real^2)
    (alpha:idx->bool) (D:idx->bool) (E:idx->bool) (delta:idx->bool)
    (mask:idx->idx) (out:idx->idx) (e:idx->idx->A).
        rh_plane_price k (rh_triv_av k) P /\
        FINITE alpha /\ ~(alpha = {}) /\ FINITE D /\ ~(D = {}) /\
        FINITE E /\ FINITE delta /\ ~(delta = {}) /\
        dist(a,t) = dist(a,l) + dist(l,m) + dist(m,t) /\
        (!y x. y IN E /\ x IN D ==> e y x IN ring_carrier k) /\
        abc_cost_stack_bound_balanced alpha D mask /\
        abc_cost_stack_bound_balanced delta E out /\
        CARD D = CARD E /\
        abc_cost_stack_bound_has_left_inv k E D e
        ==> rh_bot_le (SOME(abc_cost_stack_bound_fee a l m t alpha D delta))
              (P (tr_tensor_layout_prod (tr_tensor_layout_atom a alpha)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom l D)
                       (tr_tensor_layout_prod (tr_tensor_layout_atom m E)
                          (tr_tensor_layout_atom t delta))))
                 (\w. if ixfst w = mask (ixfst(ixsnd w)) /\
                         ixsnd(ixsnd(ixsnd w)) =
                         out (ixfst(ixsnd(ixsnd w)))
                      then e (ixfst(ixsnd(ixsnd w))) (ixfst(ixsnd w))
                      else ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `abc_cost_stack_bound_balanced alpha D mask` THEN
  REWRITE_TAC[abc_cost_stack_bound_balanced] THEN
  DISCH_THEN(X_CHOOSE_THEN `KI:idx->bool`
   (X_CHOOSE_THEN `ei:idx->idx#idx` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `abc_cost_stack_bound_balanced delta E out` THEN
  REWRITE_TAC[abc_cost_stack_bound_balanced] THEN
  DISCH_THEN(X_CHOOSE_THEN `KJ:idx->bool`
   (X_CHOOSE_THEN `ej:idx->idx#idx` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_CHAIN_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`(P:plane_price)
       (tr_tensor_layout_prod (tr_tensor_layout_atom (a:real^2) D)
                              (tr_tensor_layout_atom (t:real^2) E))
       (\w. (e:idx->idx->A) (ixsnd w) (ixfst w))`;
    `dist(a:real^2,t) * log(&(CARD(D:idx->bool)))`;
    `dist(a:real^2,l) * log(&(CARD(KI:idx->bool)))`;
    `dist(m:real^2,t) * log(&(CARD(KJ:idx->bool)))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_VAL_INJ_LEMMA THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_RETRIEVE_LEMMA THEN
    MAP_EVERY EXISTS_TAC [`ei:idx->idx#idx`; `ej:idx->idx#idx`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL ABC_COST_STACK_BOUND_PROOF_LOG_CARD_LEMMA) THEN
    MP_TAC(ISPECL [`ej:idx->idx#idx`; `E:idx->bool`; `delta:idx->bool`;
                   `KJ:idx->bool`] ABC_COST_STACK_BOUND_PROOF_LOG_CARD_LEMMA) THEN
    ASM_SIMP_TAC[abc_cost_stack_bound_fee; LIB_RLOG_NUM; CARD_EQ_0] THEN
    CONV_TAC REAL_RING]);;

let ABC_COST_STACK_BOUND_PROOF_EXTRACT_LEMMA = prove
 (`!(k:A ring) (P:plane_price)
    (a:real^2) (l:real^2) (m:real^2) (t:real^2)
    (alpha:idx->bool) (D:idx->bool) (V:idx->bool) (delta:idx->bool)
    (R:idx->bool) (E:idx->bool) (C:idx->bool) (z:idx->A) (mask:idx->idx)
    (out:idx->idx) (e:idx->idx->A) (p:idx->idx->A) (place:idx->idx->idx).
        rh_plane_price k (rh_triv_av k) P /\
        FINITE alpha /\ FINITE D /\ FINITE V /\ FINITE delta /\ FINITE R /\
        FINITE E /\ FINITE C /\ ~(C = {}) /\
        (!q. q IN abc_cost_stack_bound_shape alpha D V delta R
             ==> z q IN ring_carrier k) /\
        abc_cost_stack_bound_block k alpha D V delta R E C z mask out e p place
        ==> rh_bot_le
              (rh_bot_add
                 (P (tr_tensor_layout_prod (tr_tensor_layout_atom a alpha)
                       (tr_tensor_layout_prod (tr_tensor_layout_atom l D)
                          (tr_tensor_layout_prod (tr_tensor_layout_atom m E)
                             (tr_tensor_layout_atom t delta))))
                    (\w. if ixfst w = mask (ixfst(ixsnd w)) /\
                            ixsnd(ixsnd(ixsnd w)) =
                            out (ixfst(ixsnd(ixsnd w)))
                         then e (ixfst(ixsnd(ixsnd w))) (ixfst(ixsnd w))
                         else ring_0 k))
                 (SOME(dist(m,t) * log(&(CARD C)))))
              (P (abc_cost_stack_bound_layout a l m t alpha D V delta R) z)`,
  REPEAT GEN_TAC THEN
   REWRITE_TAC[abc_cost_stack_bound_block; abc_cost_stack_bound_has_left_inv] THEN
   STRIP_TAC THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
               REWRITE_RULE[rh_plane_price]) THEN
   ASM_SIMP_TAC[GSYM ABC_COST_STACK_BOUND_PROOF_VAL_WIRE_LEMMA] THEN
   SUBGOAL_THEN
    `!w. w IN tr_tensor_layout_fmt
               (tr_tensor_layout_prod (tr_tensor_layout_atom (a:real^2) alpha)
                  (tr_tensor_layout_prod (tr_tensor_layout_atom (l:real^2) D)
                     (tr_tensor_layout_prod (tr_tensor_layout_atom (m:real^2) E)
                        (tr_tensor_layout_atom (t:real^2) delta))))
         ==> (\w. if ixfst w = (mask:idx->idx) (ixfst(ixsnd w)) /\
                     ixsnd(ixsnd(ixsnd w)) = (out:idx->idx) (ixfst(ixsnd(ixsnd w)))
                  then (e:idx->idx->A) (ixfst(ixsnd(ixsnd w))) (ixfst(ixsnd w))
                  else ring_0 k) w IN ring_carrier k`
   ASSUME_TAC THENL
    [ABC_COST_STACK_BOUND_PROOF_FMT_TAC THEN
     ASM_SMT_TAC[TR_BASIC_IXPAIR; RING_0];
     ALL_TAC] THEN
   ASM_SIMP_TAC[GSYM RH_FLEX_PRICE_VAL_TMUL;
                ABC_COST_STACK_BOUND_PROOF_WIRE_CARRIER_LEMMA] THEN
  TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN
   MAP_EVERY EXISTS_TAC
    [`tr_tensor_layout_atom (t:real^2) (R:idx->bool)`;
     `\w. ixpair (ixpair (ixfst(ixfst(ixfst w)))
                   (ixpair (ixfst(ixsnd(ixfst(ixfst w))))
                      (ixpair (place
                                 (ixfst(ixsnd(ixsnd(ixfst(ixfst w)))))
                                 (ixfst(ixsnd(ixfst w))))
                              (ixsnd(ixsnd(ixsnd(ixfst(ixfst w))))))))
                 (ixsnd w)`;
     `\w. (q':idx->idx->A) (ixsnd(ixsnd(ixfst w))) (ixsnd w)`] THEN
   ASM_SIMP_TAC[RH_TRIV_AV_LE_ONE; tr_tensor_layout_wire;
     abc_cost_stack_bound_layout; ABC_COST_STACK_BOUND_PROOF_FMT_PROD_LEMMA;
     ABC_COST_STACK_BOUND_PROOF_FMT_ATOM_LEMMA] THEN
   REPEAT CONJ_TAC THENL
   [(ASM_REWRITE_TAC[GSYM abc_cost_stack_bound_shape]);
    ABC_COST_STACK_BOUND_PROOF_REL_TAC;
    (MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `t:real^2` THEN
   CONJ_TAC THENL
    [ABC_COST_STACK_BOUND_PROOF_REL_TAC;
     ABC_COST_STACK_BOUND_PROOF_FMT_TAC THEN
     ASM_SMT_TAC[TR_BASIC_IXPAIR; IN_RMATRIX]]);
    (REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
   MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
    [`a0:idx`; `x0:idx`; `y0:idx`; `b0:idx`; `c0:idx`; `c1:idx`] THEN
   REWRITE_TAC[TR_BASIC_IXPAIR; tr_tensor_tmul; tr_tensor_wire]) THEN
    (TRANS_TAC EQ_TRANS
    `ring_sum (k:A ring) R
       (\i. ring_mul k (if a0 = (mask:idx->idx) x0 /\ b0 = (out:idx->idx) y0
                        then ring_mul k ((e:idx->idx->A) y0 x0)
                                        ((p:idx->idx->A) i c0)
                        else ring_0 k)
                       ((q':idx->idx->A) c1 i))` THEN
   CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[RING_SUM_EQ]] THEN
   SUBGOAL_THEN `!i. i IN R ==> (q':idx->idx->A) c1 i IN ring_carrier k /\
                                (p:idx->idx->A) i c0 IN ring_carrier k`
   ASSUME_TAC THENL
    [UNDISCH_TAC `(q':idx->idx->A) IN rmatrix k C R` THEN
     ASM_SIMP_TAC[IN_RMATRIX];
     ALL_TAC] THEN
   ASM_CASES_TAC `a0 = (mask:idx->idx) x0 /\ b0 = (out:idx->idx) y0` THEN
   ASM_REWRITE_TAC[] THENL
    [ALL_TAC;
     ASM_SIMP_TAC[RING_MUL_LZERO; TR_TENSOR_LAYOUT_COND_01; RING_SUM_EQ_0]] THEN
   TRANS_TAC EQ_TRANS
    `ring_mul (k:A ring) ((e:idx->idx->A) y0 x0)
       (ring_sum k R (\i. ring_mul k ((q':idx->idx->A) c1 i)
                                     ((p:idx->idx->A) i c0)))` THEN
   CONJ_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o SPECL [`c1:idx`; `c0:idx`] o
                   REWRITE_RULE[FUN_EQ_THM] o
                   check (fun th -> is_eq (concl th) &&
                          free_in `q':idx->idx->A` (concl th))) THEN
     ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT];
     ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL; RING_SUM_EQ; RING_MUL_AC]])]);;

let ABC_COST_STACK_BOUND_PROOF_HALF_LEMMA = prove
 (`!x:real^2. (&1 / &2) % x + (&1 / &2) % x = x`,
  VECTOR_ARITH_TAC);;

let ABC_COST_STACK_BOUND_PROOF_CONVEX_LEMMA = prove
 (`!(k:A ring) v (P:plane_price)
    (a:real^2) (l:real^2) (m:real^2) (t:real^2) (l':real^2) (m':real^2)
    (l0:real^2) (m0:real^2)
    (alpha:idx->bool) (D:idx->bool) (E:idx->bool) (delta:idx->bool)
    (W:idx->A).
        rh_plane_price k v P /\
        FINITE alpha /\ FINITE D /\ FINITE E /\ FINITE delta /\
        (!w. w IN ixprod alpha (ixprod D (ixprod E delta))
             ==> W w IN ring_carrier k) /\
        l0 = (&1 / &2) % l + (&1 / &2) % l' /\
        m0 = (&1 / &2) % m + (&1 / &2) % m'
        ==> rh_flex_price_real P
              (tr_tensor_layout_prod (tr_tensor_layout_atom a alpha)
                 (tr_tensor_layout_prod (tr_tensor_layout_atom l0 D)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom m0 E)
                       (tr_tensor_layout_atom t delta)))) W <=
            &1 / &2 *
            rh_flex_price_real P
              (tr_tensor_layout_prod (tr_tensor_layout_atom a alpha)
                 (tr_tensor_layout_prod (tr_tensor_layout_atom l D)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom m E)
                       (tr_tensor_layout_atom t delta)))) W +
            &1 / &2 *
            rh_flex_price_real P
              (tr_tensor_layout_prod (tr_tensor_layout_atom a alpha)
                 (tr_tensor_layout_prod (tr_tensor_layout_atom l' D)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom m' E)
                       (tr_tensor_layout_atom t delta)))) W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
     `tr_tensor_layout_prod (tr_tensor_layout_atom 0 alpha)
        (tr_tensor_layout_prod (tr_tensor_layout_atom 1 D)
           (tr_tensor_layout_prod (tr_tensor_layout_atom 2 E)
              (tr_tensor_layout_atom 3 delta)))`;
     `W:idx->A`] RH_PRICE_CONVEX_ON_REAL) THEN
   ANTS_TAC THENL
    [ASM_SIMP_TAC[ABC_COST_STACK_BOUND_PROOF_FMT_PROD_LEMMA;
                  ABC_COST_STACK_BOUND_PROOF_FMT_ATOM_LEMMA];
     ALL_TAC] THEN
   DISCH_THEN(MP_TAC o SPECL
    [`\i:num. if i = 0 then (a:real^2) else if i = 1 then (l:real^2)
              else if i = 2 then (m:real^2) else (t:real^2)`;
     `\i:num. if i = 0 then (a:real^2) else if i = 1 then (l':real^2)
              else if i = 2 then (m':real^2) else (t:real^2)`;
     `&1 / &2`; `&1 / &2`]) THEN
   ASM_SMT_TAC[TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_MAP_ATOM;
     ABC_COST_STACK_BOUND_PROOF_HALF_LEMMA]);;

let ABC_COST_STACK_BOUND_PROOF_SAME_BOT_LEMMA = prove
 (`!(k:A ring) v (P:flex_price) L L' TT.
        rh_flex_price k v P /\
        tr_tensor_layout_fmt L = tr_tensor_layout_fmt L' /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> (P L TT = NONE <=> P L' TT = NONE)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_EQ_BOT]);;

let ABC_COST_STACK_BOUND_PROOF_FINAL_LEMMA = prove
 (`!(Z:real option) (Z':real option) (C0:real option) (C1:real option)
    (C2:real option) f0 u u' bench' target.
        rh_bot_le (SOME f0) C0 /\
        (C1 = NONE <=> C0 = NONE) /\ (C2 = NONE <=> C0 = NONE) /\
        rh_bot_le (rh_bot_add C1 (SOME u)) Z /\
        rh_bot_le (rh_bot_add C2 (SOME u')) Z' /\
        rh_bot_le Z' (SOME bench') /\
        rh_bot_unbot (&0) C0 <=
        &1 / &2 * rh_bot_unbot (&0) C1 + &1 / &2 * rh_bot_unbot (&0) C2 /\
        target <= &2 * f0 - bench' + u + u'
        ==> rh_bot_le (SOME target) Z`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; rh_bot_add; rh_bot_unbot;
              option_DISTINCT] THEN
  REAL_ARITH_TAC);;

let ABC_COST_STACK_BOUND_STACK_BOUND = prove
 (`!(k:A ring) (P:plane_price)
    (a:real^2) (l:real^2) (m:real^2) (t:real^2)
    (alpha:idx->bool) (D:idx->bool) (V:idx->bool) (delta:idx->bool)
    (R:idx->bool) (z:idx->A) (mask:idx->idx).
        rh_plane_price k (rh_triv_av k) P /\
        FINITE alpha /\ ~(alpha = {}) /\ FINITE D /\ ~(D = {}) /\
        FINITE V /\ FINITE delta /\ ~(delta = {}) /\ FINITE R /\ ~(R = {}) /\
        (!q. q IN abc_cost_stack_bound_shape alpha D V delta R
             ==> z q IN ring_carrier k) /\
        (!x. x IN D ==> mask x IN alpha) /\
        abc_cost_stack_bound_copied k alpha D V delta R z mask
        ==> rh_bot_le
              (P (abc_cost_stack_bound_layout a l m t alpha D V delta R) z)
              (SOME(abc_cost_stack_bound_benchmark a l m t alpha D delta R)) /\
            !(E:idx->bool) (C:idx->bool) (out:idx->idx) (e:idx->idx->A)
             (p:idx->idx->A) (place:idx->idx->idx)
             (l':real^2) (m':real^2) (l0:real^2) (m0:real^2).
                FINITE E /\ FINITE C /\ ~(C = {}) /\
                (!y. y IN E ==> out y IN delta) /\
                abc_cost_stack_bound_mirror a l m t l' m' l0 m0 /\
                abc_cost_stack_bound_block k alpha D V delta R E C z mask out
                  e p place
                ==> rh_bot_le
                      (SOME(abc_cost_stack_bound_benchmark a l m t alpha D
                              delta R -
                            &2 * (abc_cost_stack_bound_fee a l m t alpha D
                                    delta -
                                  abc_cost_stack_bound_fee a l0 m0 t alpha D
                                    delta +
                                  dist(m,t) * (log(&(CARD R)) -
                                               log(&(CARD C))))))
                      (P (abc_cost_stack_bound_layout a l m t alpha D V
                            delta R) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL ABC_COST_STACK_BOUND_PROOF_UPPER_LEMMA) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
               REWRITE_RULE[rh_plane_price]) THEN
   UNDISCH_TAC `abc_cost_stack_bound_block (k:A ring) alpha D V delta R E C
                  z mask out e p place` THEN
   DISCH_THEN(fun th -> ASSUME_TAC th THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[abc_cost_stack_bound_block] th)) THEN
   SUBGOAL_THEN
    `dist(a:real^2,t) = dist(a,l0) + dist(l0,m0) + dist(m0,t) /\
     dist(a,l') = dist(a,l) /\ dist(l',m') = dist(l,m) /\
     dist(m',t) = dist(m,t)`
   STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[abc_cost_stack_bound_mirror]; ALL_TAC] THEN
   ABBREV_TAC
    `G = \(l:real^2) (m:real^2).
           (P:plane_price)
             (tr_tensor_layout_prod (tr_tensor_layout_atom (a:real^2) alpha)
                (tr_tensor_layout_prod (tr_tensor_layout_atom l D)
                   (tr_tensor_layout_prod (tr_tensor_layout_atom m E)
                      (tr_tensor_layout_atom (t:real^2) delta))))
             (\w. if ixfst w = (mask:idx->idx) (ixfst(ixsnd w)) /\
                     ixsnd(ixsnd(ixsnd w)) =
                     (out:idx->idx) (ixfst(ixsnd(ixsnd w)))
                  then (e:idx->idx->A) (ixfst(ixsnd(ixsnd w))) (ixfst(ixsnd w))
                  else ring_0 (k:A ring))` THEN
   MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_FINAL_LEMMA THEN
   MAP_EVERY EXISTS_TAC
    [`(P:plane_price)
        (abc_cost_stack_bound_layout a l' m' t alpha D V delta R) z`;
     `(G:real^2->real^2->real option) l0 m0`;
     `(G:real^2->real^2->real option) l m`;
     `(G:real^2->real^2->real option) l' m'`;
     `abc_cost_stack_bound_fee a l0 m0 t alpha D delta`;
     `dist(m:real^2,t) * log(&(CARD(C:idx->bool)))`;
     `dist(m':real^2,t) * log(&(CARD(C:idx->bool)))`;
     `abc_cost_stack_bound_benchmark a l' m' t alpha D delta R`] THEN
   EXPAND_TAC "G" THEN
   (let SAME_TAC =
      TR_ASM_MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_SAME_BOT_LEMMA THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ABC_COST_STACK_BOUND_PROOF_FMT_PROD_LEMMA;
                     ABC_COST_STACK_BOUND_PROOF_FMT_ATOM_LEMMA];
        ABC_COST_STACK_BOUND_PROOF_FMT_TAC THEN
        ASM_SMT_TAC[TR_BASIC_IXPAIR; RING_0]]
    and EXTRACT_TAC =
      MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_EXTRACT_LEMMA THEN
      MAP_EVERY EXISTS_TAC [`p:idx->idx->A`; `place:idx->idx->idx`] THEN
      ASM_REWRITE_TAC[] in
    REPEAT CONJ_TAC THENL
   [(MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_FLAT_LEMMA THEN ASM_REWRITE_TAC[]);
    SAME_TAC; SAME_TAC; EXTRACT_TAC; EXTRACT_TAC;
    (MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_UPPER_LEMMA THEN
   MAP_EVERY EXISTS_TAC [`k:A ring`; `mask:idx->idx`] THEN ASM_REWRITE_TAC[]);
    (REWRITE_TAC[GSYM rh_flex_price_real] THEN
   TR_ASM_MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_CONVEX_LEMMA THEN
   ASM_REWRITE_TAC[] THEN
   CONJ_TAC THENL
    [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
     ASM_SMT_TAC[TR_BASIC_IXPAIR; RING_0];
     ASM_SMT_TAC[abc_cost_stack_bound_mirror]]);
    (ASM_REWRITE_TAC[abc_cost_stack_bound_benchmark; abc_cost_stack_bound_fee] THEN
     ASM_SIMP_TAC[LIB_RLOG_NUM; CARD_EQ_0] THEN
   REAL_ARITH_TAC)]));;
