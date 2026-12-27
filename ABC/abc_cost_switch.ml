(* ========================================================================= *)
(* The cost of imposing an equality f = h on an array, where the label f is  *)
(* available at two sites a, b on its support and the label h at the site c  *)
(* (ABC_COST_COPY_FILTER_BOUND). In particular one can adjoin a dummy leg    *)
(* at c and impose that its index is f; this copies f from a, b to c. The    *)
(* proof adjoins two wires and a shared catalyst label indexed by a          *)
(* 3-AP-free set (Behrend), and lets the tensor power grow                   *)
(* (ABC_COST_SWITCH_LIMIT_LEMMA).                                            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml,                         *)
(* Tensor/rh_price_sum.ml).                                                  *)
(* - The price is P with rh_plane_price k v P; the tensors are               *)
(*   TT U:idx->A with TT in ring_carrier k on the format; that TT x is not   *)
(*   zero is written with ring_0 k.                                          *)
(* - The labels are in a FINITE nonempty set J of any type B; f g h:idx->B   *)
(*   have values in J on the format; that the label f is available at the    *)
(*   site a is tr_tensor_layout_at L a f.                                    *)
(* - The hypotheses that f = g on the support of TT and that U is TT where   *)
(*   f = h and zero elsewhere are asked on the format. The logarithm of      *)
(*   the number of labels is log(&(CARD J)); the sum of the price of TT      *)
(*   and a real number c is rh_bot_add (P L TT) (SOME c).                    *)
(* - The lemmas: ABC_COST_SWITCH_PULL_LEMMA is the step with the two wires   *)
(*   and the catalyst (a coordinate restriction: _LOCAL_LEMMA and            *)
(*   _IDENTITY_LEMMA), _ESTIMATE_LEMMA its estimate of the prices,           *)
(*   _LIMIT_LEMMA the passage to the limit (with _QUAD_LEMMA). The           *)
(*   3-AP-free sets are the Behrend sets of RH_TENSOR_RATE_TRIANGLE_BEHREND  *)
(*   (Tensor/rh_tensor_rate_triangle.ml, below 2^(m(m+1))): for m >= 2 the   *)
(*   tensor power n is the largest with CARD J^n <= 2^(m(m+1))               *)
(*   (_MAX_POW_LEMMA), the power labels are numbered below 2^(m(m+1))        *)
(*   (_POWER_LEMMA, _STEP_LEMMA), and the error terms are O(m) against       *)
(*   n log(CARD J), which is about m^2 log 2 (_LIMIT_LEMMA). CARD J = 1 is   *)
(*   direct (U = TT on the format).                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
needs "Tensor/rh_tensor_rate_triangle.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_SWITCH_LOCAL_ALT_LEMMA = prove
 (`!(L:(S)layout) M f.
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> !s. tr_tensor_layout_rel L s x y
                       ==> tr_tensor_layout_rel M s (f x) (f y))
        ==> tr_tensor_layout_local L M f`,
  REWRITE_TAC[tr_tensor_layout_local] THEN MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let ABC_COST_SWITCH_FMT_ATOM_LEMMA = prove
 (`!(s:S) X. FINITE X ==> tr_tensor_layout_fmt (tr_tensor_layout_atom s X) = X`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM]);;

let ABC_COST_SWITCH_REL_ATOM_LEMMA = prove
 (`!(s:S) X t x y.
        FINITE X
        ==> (tr_tensor_layout_rel (tr_tensor_layout_atom s X) t x y <=>
             x IN X /\ y IN X /\ (t = s ==> x = y))`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM]);;

let ABC_COST_SWITCH_FMT_PROD_LEMMA = prove
 (`!(L:(S)layout) M.
        tr_tensor_layout_fmt (tr_tensor_layout_prod L M) =
        ixprod (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M)`,
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD]);;

let ABC_COST_SWITCH_WIRE_CARRIER_LEMMA = prove
 (`!(k:A ring) x. tr_tensor_wire k x IN ring_carrier k`,
  ASM_SMT_TAC[tr_tensor_wire; RING_0; RING_1]);;

let ABC_COST_SWITCH_FMT_SHARED_LEMMA = prove
 (`!(a:real^2) b c (X:idx->bool).
        FINITE X
        ==> tr_tensor_layout_fmt
              (tr_tensor_layout_shared {i:num | i < 3}
                 (\i. if i = 0 then a else if i = 1 then b else c) X) =
            ixpi {i:num | i < 3} (\i. X)`,
  ASM_SIMP_TAC[tr_tensor_layout_shared; TR_TENSOR_LAYOUT_REL_PI; FINITE_NUMSEG_LT;
    ABC_COST_SWITCH_FMT_ATOM_LEMMA]);;

let ABC_COST_SWITCH_DECODE_LEMMA = prove
 (`!t. (@s. Ixn t = Ixn s) = t`,
  REWRITE_TAC[TR_BASIC_IXN_SELECT]);;

let ABC_COST_SWITCH_IN_IMAGE_LEMMA = prove
 (`!(S:num->bool) q.
        q IN IMAGE Ixn S
        ==> (@t. q = Ixn t) IN S /\ q = Ixn(@t. q = Ixn t)`,
  ASM_SMT_TAC[IN_IMAGE]);;

let ABC_COST_SWITCH_MATCH_LEMMA = prove
 (`!(S:num->bool) (e1:num) (e2:num) (t0:num) (t1:num) (t2:num).
        (!x y z. x IN S /\ y IN S /\ z IN S /\ x + z = 2 * y ==> x = y) /\
        t0 IN S /\ t1 IN S /\ t2 IN S
        ==> (e1 + t0 = e2 + t2 /\ e1 + 2 * t1 = e2 + 2 * t2 <=>
             e1 = e2 /\ t0 = t1 /\ t1 = t2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN SUBGOAL_THEN `(t0:num) = t1` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
      ASM_ARITH_TAC];
    ARITH_TAC]);;

let ABC_COST_SWITCH_NUMSEG3_LEMMA = prove
 (`{i:num | i < 3} = {0,1,2}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC);;

let ABC_COST_SWITCH_REL_SHARED_LEMMA = prove
 (`!(a:real^2) b c (X:idx->bool) s p p'.
        FINITE X
        ==> (tr_tensor_layout_rel
               (tr_tensor_layout_shared {i:num | i < 3}
                  (\i. if i = 0 then a else if i = 1 then b else c) X) s p p' <=>
             p IN ixpi {i:num | i < 3} (\i. X) /\
             p' IN ixpi {i:num | i < 3} (\i. X) /\
             (ixapp {i:num | i < 3} p 0 IN X /\ ixapp {i:num | i < 3} p' 0 IN X /\
              (s = a ==> ixapp {i:num | i < 3} p 0 = ixapp {i:num | i < 3} p' 0)) /\
             (ixapp {i:num | i < 3} p 1 IN X /\ ixapp {i:num | i < 3} p' 1 IN X /\
              (s = b ==> ixapp {i:num | i < 3} p 1 = ixapp {i:num | i < 3} p' 1)) /\
             (ixapp {i:num | i < 3} p 2 IN X /\ ixapp {i:num | i < 3} p' 2 IN X /\
              (s = c ==> ixapp {i:num | i < 3} p 2 = ixapp {i:num | i < 3} p' 2)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_layout_shared; TR_TENSOR_LAYOUT_REL_PI;
    FINITE_NUMSEG_LT; TR_TENSOR_LAYOUT_REL_ATOM] THEN
  ASM_SMT_TAC[]);;

let ABC_COST_SWITCH_SHARED_APPLY_LEMMA = prove
 (`!(k:A ring) p.
        tr_tensor_shared k {i:num | i < 3} p =
        if ixapp {i:num | i < 3} p 0 = ixapp {i:num | i < 3} p 1 /\
           ixapp {i:num | i < 3} p 1 = ixapp {i:num | i < 3} p 2
        then ring_1 k else ring_0 k`,
  ASM_SMT_TAC[tr_tensor_shared]);;

let ABC_COST_SWITCH_IXN_IN_IXNUMS_LEMMA = prove
 (`!i n. Ixn i IN ixnums n <=> i < n`,
  REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN MESON_TAC[]);;
let ABC_COST_SWITCH_LOCAL_LEMMA = prove
 (`!(L:(real^2)layout) (a:real^2) (b:real^2) (c:real^2) (J:B->bool)
    (f:idx->B) (g:idx->B) (h:idx->B) (e:B->num) (K:num) (S:num->bool).
        (!x. x IN tr_tensor_layout_fmt L
             ==> f x IN J /\ g x IN J /\ h x IN J) /\
        tr_tensor_layout_at L a f /\ tr_tensor_layout_at L b g /\
        tr_tensor_layout_at L c h /\
        (!x. x IN J ==> e x < K) /\ S SUBSET {t | t < K} /\ FINITE S
        ==> tr_tensor_layout_local
              (tr_tensor_layout_prod L
                 (tr_tensor_layout_shared {i:num | i < 3}
                    (\i. if i = 0 then a else if i = 1 then b else c)
                    (IMAGE Ixn S)))
              (tr_tensor_layout_prod L
                 (tr_tensor_layout_prod
                    (tr_tensor_layout_wire a c (ixnums (3 * K)))
                    (tr_tensor_layout_wire b c (ixnums (3 * K)))))
              (\w. ixpair (ixfst w)
                    (ixpair
                      (ixpair (Ixn(e(f(ixfst w)) +
                                   (@t. ixapp {i:num | i < 3} (ixsnd w) 0 = Ixn t)))
                              (Ixn(e(h(ixfst w)) +
                                   (@t. ixapp {i:num | i < 3} (ixsnd w) 2 = Ixn t))))
                      (ixpair (Ixn(e(g(ixfst w)) +
                                   2 * (@t. ixapp {i:num | i < 3} (ixsnd w) 1 = Ixn t)))
                              (Ixn(e(h(ixfst w)) +
                                   2 * (@t. ixapp {i:num | i < 3} (ixsnd w) 2 = Ixn t))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
   MATCH_MP_TAC ABC_COST_SWITCH_LOCAL_ALT_LEMMA THEN
   REWRITE_TAC[ABC_COST_SWITCH_FMT_PROD_LEMMA; IMP_CONJ; RIGHT_FORALL_IMP_THM;
     TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
    [`x:idx`; `p:idx`; `x':idx`; `p':idx`] THEN
   X_GEN_TAC `s:real^2` THEN
   ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_REL_PROD_PAIR; tr_tensor_layout_wire;
     ABC_COST_SWITCH_REL_SHARED_LEMMA; FINITE_IMAGE; ABC_COST_SWITCH_REL_ATOM_LEMMA;
     TR_BASIC_FINITE_IXNUMS] THEN
   STRIP_TAC THEN
   REPEAT(FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1 o
                        MATCH_MP ABC_COST_SWITCH_IN_IMAGE_LEMMA)) THEN
  REWRITE_TAC[ABC_COST_SWITCH_IXN_IN_IXNUMS_LEMMA; TR_BASIC_IDX_INJ] THEN
   ASM_SMT_TAC[tr_tensor_layout_at]);;

let ABC_COST_SWITCH_IDENTITY_LEMMA = prove
 (`!(k:A ring) (L:(real^2)layout) (J:B->bool) (TT:idx->A) (U:idx->A)
    (f:idx->B) (g:idx->B) (h:idx->B) (e:B->num) (S:num->bool) x p.
        (!x. x IN tr_tensor_layout_fmt L
             ==> f x IN J /\ g x IN J /\ h x IN J) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)
             ==> f x = g x) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x = if f x = h x then TT x else ring_0 k) /\
        (!x y. x IN J /\ y IN J /\ e x = e y ==> x = y) /\
        (!x y z. x IN S /\ y IN S /\ z IN S /\ x + z = 2 * y ==> x = y) /\
        x IN tr_tensor_layout_fmt L /\
        p IN ixpi {i:num | i < 3} (\i. IMAGE Ixn S)
        ==> ring_mul k (U x) (tr_tensor_shared k {i:num | i < 3} p) =
            ring_mul k (TT x)
              (ring_mul k
                 (tr_tensor_wire k
                    (ixpair (Ixn(e(f x) + (@t. ixapp {i:num | i < 3} p 0 = Ixn t)))
                            (Ixn(e(h x) + (@t. ixapp {i:num | i < 3} p 2 = Ixn t)))))
                 (tr_tensor_wire k
                    (ixpair (Ixn(e(g x) +
                                 2 * (@t. ixapp {i:num | i < 3} p 1 = Ixn t)))
                            (Ixn(e(h x) +
                                 2 * (@t. ixapp {i:num | i < 3} p 2 = Ixn t))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `!i. i < 3 ==> ixapp {i:num | i < 3} p i IN IMAGE Ixn S`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT]; ALL_TAC] THEN
   ASM_SMT_TAC[ABC_COST_SWITCH_IN_IMAGE_LEMMA; ABC_COST_SWITCH_MATCH_LEMMA;
     ABC_COST_SWITCH_SHARED_APPLY_LEMMA; TR_TENSOR_WIRE_APPLY; RING_MUL_RID; RING_MUL_RZERO; RING_0;
     RING_1]);;

let ABC_COST_SWITCH_PULL_LEMMA = prove
 (`!(k:A ring) v (P:plane_price)
    (L:(real^2)layout) (a:real^2) (b:real^2) (c:real^2) (J:B->bool)
    (TT:idx->A) (U:idx->A) (f:idx->B) (g:idx->B) (h:idx->B)
    (e:B->num) (K:num) (S:num->bool).
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> f x IN J /\ g x IN J /\ h x IN J) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_at L a f /\ tr_tensor_layout_at L b g /\
        tr_tensor_layout_at L c h /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)
             ==> f x = g x) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x = if f x = h x then TT x else ring_0 k) /\
        (!x. x IN J ==> e x < K) /\
        (!x y. x IN J /\ y IN J /\ e x = e y ==> x = y) /\
        S SUBSET {t | t < K} /\ FINITE S /\
        (!x y z. x IN S /\ y IN S /\ z IN S /\ x + z = 2 * y ==> x = y)
        ==> rh_bot_le
              (P (tr_tensor_layout_prod L
                    (tr_tensor_layout_shared {i:num | i < 3}
                       (\i. if i = 0 then a else if i = 1 then b else c)
                       (IMAGE Ixn S)))
                 (tr_tensor_tmul k U (tr_tensor_shared k {i:num | i < 3})))
              (P (tr_tensor_layout_prod L
                    (tr_tensor_layout_prod
                       (tr_tensor_layout_wire a c (ixnums (3 * K)))
                       (tr_tensor_layout_wire b c (ixnums (3 * K)))))
                 (tr_tensor_tmul k TT
                    (tr_tensor_tmul k (tr_tensor_wire k) (tr_tensor_wire k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
   TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL THEN
   EXISTS_TAC
    `\w. ixpair (ixfst w)
          (ixpair
            (ixpair (Ixn(e((f:idx->B)(ixfst w)) +
                         (@t. ixapp {i:num | i < 3} (ixsnd w) 0 = Ixn t)))
                    (Ixn(e((h:idx->B)(ixfst w)) +
                         (@t. ixapp {i:num | i < 3} (ixsnd w) 2 = Ixn t))))
            (ixpair (Ixn(e((g:idx->B)(ixfst w)) +
                         2 * (@t. ixapp {i:num | i < 3} (ixsnd w) 1 = Ixn t)))
                    (Ixn(e(h(ixfst w)) +
                         2 * (@t. ixapp {i:num | i < 3} (ixsnd w) 2 = Ixn t)))))` THEN
   REPEAT CONJ_TAC THENL
   [(REWRITE_TAC[ABC_COST_SWITCH_FMT_PROD_LEMMA; TR_BASIC_FORALL_IN_IXPROD;
               tr_tensor_tmul; TR_BASIC_IXPAIR] THEN
   REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
   ASM_SIMP_TAC[ABC_COST_SWITCH_WIRE_CARRIER_LEMMA]);
    MATCH_MP_TAC ABC_COST_SWITCH_LOCAL_LEMMA THEN ASM_SMT_TAC[];
    SIMP_TAC[ABC_COST_SWITCH_FMT_PROD_LEMMA; ABC_COST_SWITCH_FMT_SHARED_LEMMA; FINITE_IMAGE;
      ASSUME `FINITE (S:num->bool)`; TR_BASIC_FORALL_IN_IXPROD] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `p:idx`] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_tmul; TR_BASIC_IXPAIR] THEN
    MATCH_MP_TAC ABC_COST_SWITCH_IDENTITY_LEMMA THEN
    ASM_SMT_TAC[]]);;

let ABC_COST_SWITCH_IMAGE3_LEMMA = prove
 (`!(a:real^2) b c.
        IMAGE (\i. if i = 0 then a else if i = 1 then b else c) {i:num | i < 3} =
        {a,b,c}`,
  ASM_SMT_TAC[ABC_COST_SWITCH_NUMSEG3_LEMMA; IMAGE_CLAUSES]);;

let ABC_COST_SWITCH_ESTIMATE_LEMMA = prove
 (`!(k:A ring) v (P:plane_price)
    (L:(real^2)layout) (a:real^2) (b:real^2) (c:real^2) (J:B->bool)
    (TT:idx->A) (U:idx->A) (f:idx->B) (g:idx->B) (h:idx->B)
    (e:B->num) (K:num) (S:num->bool).
        rh_plane_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> f x IN J /\ g x IN J /\ h x IN J) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_at L a f /\ tr_tensor_layout_at L b g /\
        tr_tensor_layout_at L c h /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)
             ==> f x = g x) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x = if f x = h x then TT x else ring_0 k) /\
        (!x. x IN J ==> e x < K) /\
        (!x y. x IN J /\ y IN J /\ e x = e y ==> x = y) /\
        S SUBSET {t | t < K} /\ FINITE S /\ ~(S = {}) /\
        (!x y z. x IN S /\ y IN S /\ z IN S /\ x + z = 2 * y ==> x = y)
        ==> rh_bot_le
              (rh_bot_add (P L U)
                 (SOME(tr_tensor_flat_width {a,b,c} * log(&(CARD S)))))
              (rh_bot_add (P L TT)
                 (SOME((dist(a,c) + dist(b,c)) * log(&(3 * K)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [rh_plane_price]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
                    ==> (U:idx->A) x IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < K` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_COST_SWITCH_PULL_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN `!x y. x IN J /\ y IN J /\ (e:B->num) x = e y ==> x = y`
   (K ALL_TAC) THEN
  UNDISCH_THEN
   `!x y z. x IN S /\ y IN S /\ z IN S /\ x + z = 2 * y ==> x = y`
   (K ALL_TAC) THEN
  ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_TMUL; RH_PRICE_VAL_SHARED; RH_PRICE_VAL_WIRE;
               tr_tensor_shared; TR_TENSOR_LAYOUT_COND_01; RING_MUL;
               tr_tensor_tmul; ABC_COST_SWITCH_WIRE_CARRIER_LEMMA; FINITE_NUMSEG_LT;
               ABC_COST_SWITCH_NUMSEG3_LEMMA; NOT_INSERT_EMPTY; FINITE_IMAGE;
               IMAGE_EQ_EMPTY; CARD_IMAGE_INJ; TR_BASIC_IDX_INJ;
               ABC_COST_SWITCH_IMAGE3_LEMMA; TR_BASIC_FINITE_IXNUMS;
               TR_BASIC_IXNUMS_EQ_EMPTY; MULT_EQ_0; ARITH_EQ;
               GSYM LT_NZ; TR_TENSOR_FLAT_CAP_WIDTH_PAIR; TR_BASIC_CARD_IXNUMS;
               rh_bot_add; REAL_ADD_RDISTRIB]);;

let ABC_COST_SWITCH_TPOW_FMT_LEMMA = prove
 (`!(L:(real^2)layout) n x i.
        x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n) /\ i < n
        ==> ixapp {i:num | i < n} x i IN tr_tensor_layout_fmt L`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_BASIC_IXAPP_IN_IXPOW]);;

let ABC_COST_SWITCH_TPOW_AT_LEMMA = prove
 (`!(L:(real^2)layout) s (f:idx->B) n.
        tr_tensor_layout_at L s f
        ==> tr_tensor_layout_at (tr_tensor_layout_pow L n) s
              (\x. RESTRICTION {i:num | i < n}
                     (\i. f (ixapp {i:num | i < n} x i)))`,
  ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_POW; RESTRICTION_EXTENSION]);;

let ABC_COST_SWITCH_TPOW_IN_LEMMA = prove
 (`!(L:(real^2)layout) (f:idx->B) J n x.
        (!x. x IN tr_tensor_layout_fmt L ==> f x IN J) /\
        x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
        ==> RESTRICTION {i:num | i < n} (\i. f (ixapp {i:num | i < n} x i)) IN
            cartesian_product {i:num | i < n} (\i. J)`,
  ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; ABC_COST_SWITCH_TPOW_FMT_LEMMA]);;

let ABC_COST_SWITCH_TPOW_HE_LEMMA = prove
 (`!(k:A ring) (L:(real^2)layout) (TT:idx->A) (f:idx->B) g n.
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k) ==> f x = g x)
        ==> !x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n) /\
                ~(tr_tensor_tpow k TT n x = ring_0 k)
                ==> RESTRICTION {i:num | i < n}
                      (\i. f (ixapp {i:num | i < n} x i)) =
                    RESTRICTION {i:num | i < n}
                      (\i. g (ixapp {i:num | i < n} x i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_COST_SWITCH_TPOW_FMT_LEMMA THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN UNDISCH_TAC `~(tr_tensor_tpow (k:A ring) TT n x = ring_0 k)` THEN
    ASM_SIMP_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT_ZERO; FINITE_NUMSEG_LT; IN_ELIM_THM]]);;

let ABC_COST_SWITCH_TPOW_HU_LEMMA = prove
 (`!(k:A ring) (L:(real^2)layout) (TT:idx->A) U (f:idx->B) h n.
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x = if f x = h x then TT x else ring_0 k)
        ==> !x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
                ==> tr_tensor_tpow k U n x =
                    if RESTRICTION {i:num | i < n}
                         (\i. f (ixapp {i:num | i < n} x i)) =
                       RESTRICTION {i:num | i < n}
                         (\i. h (ixapp {i:num | i < n} x i))
                    then tr_tensor_tpow k TT n x else ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ; ABC_COST_SWITCH_TPOW_FMT_LEMMA; RING_PRODUCT_ZERO;
    FINITE_NUMSEG_LT]);;

let ABC_COST_SWITCH_CARD_POW_LEMMA = prove
 (`!(J:B->bool) n.
        FINITE J
        ==> FINITE(cartesian_product {i:num | i < n} (\i. J)) /\
            CARD(cartesian_product {i:num | i < n} (\i. J)) = CARD J EXP n`,
  ASM_SMT_TAC[TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT; NPRODUCT_CONST; CARD_NUMSEG_LT]);;

let ABC_COST_SWITCH_VAL_TPOW_LEMMA = prove
 (`!(k:A ring) v (P:plane_price) L TT n t.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        P L TT = SOME t
        ==> P (tr_tensor_layout_pow L n) (tr_tensor_tpow k TT n) =
            SOME(&n * t)`,
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_TPOW; RH_BOT_SUM_SOME; SUM_CONST; FINITE_NUMSEG_LT;
      CARD_NUMSEG_LT]);;

let ABC_COST_SWITCH_POWER_LEMMA = prove
 (`!(k:A ring) v (P:plane_price)
    (L:(real^2)layout) (a:real^2) (b:real^2) (c:real^2) (J:B->bool)
    (TT:idx->A) (U:idx->A) (f:idx->B) (g:idx->B) (h:idx->B)
    (n:num) (K:num) (S:num->bool).
        rh_plane_price k v P /\ FINITE J /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> f x IN J /\ g x IN J /\ h x IN J) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_at L a f /\ tr_tensor_layout_at L b g /\
        tr_tensor_layout_at L c h /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)
             ==> f x = g x) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x = if f x = h x then TT x else ring_0 k) /\
        CARD J EXP n <= K /\
        S SUBSET {t | t < K} /\ FINITE S /\ ~(S = {}) /\
        (!x y z. x IN S /\ y IN S /\ z IN S /\ x + z = 2 * y ==> x = y)
        ==> rh_bot_le
              (rh_bot_add (P (tr_tensor_layout_pow L n) (tr_tensor_tpow k U n))
                 (SOME(tr_tensor_flat_width {a,b,c} * log(&(CARD S)))))
              (rh_bot_add (P (tr_tensor_layout_pow L n) (tr_tensor_tpow k TT n))
                 (SOME((dist(a,c) + dist(b,c)) * log(&(3 * K)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(SPEC_ALL ABC_COST_SWITCH_CARD_POW_LEMMA) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`cartesian_product {i:num | i < n} (\i. (J:B->bool))`;
                  `{i:num | i < K}`] CARD_LE_INJ) THEN
   ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
   DISCH_THEN(X_CHOOSE_THEN `e:(num->B)->num` STRIP_ASSUME_TAC) THEN
   MATCH_MP_TAC(INST_TYPE [`:num->B`,`:B`] ABC_COST_SWITCH_ESTIMATE_LEMMA) THEN
   MAP_EVERY EXISTS_TAC
    [`k:A ring`; `v:A->real`;
     `cartesian_product {i:num | i < n} (\i. (J:B->bool))`;
     `\x. RESTRICTION {i:num | i < n} (\i. (f:idx->B) (ixapp {i:num | i < n} x i))`;
     `\x. RESTRICTION {i:num | i < n} (\i. (g:idx->B) (ixapp {i:num | i < n} x i))`;
     `\x. RESTRICTION {i:num | i < n} (\i. (h:idx->B) (ixapp {i:num | i < n} x i))`;
     `e:(num->B)->num`] THEN
   ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
   TRY(MATCH_MP_TAC ABC_COST_SWITCH_TPOW_AT_LEMMA THEN
       FIRST_ASSUM ACCEPT_TAC) THENL
    [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_COST_SWITCH_TPOW_IN_LEMMA THEN
     EXISTS_TAC `L:(real^2)layout` THEN ASM_SIMP_TAC[];
     REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT];
     MATCH_MP_TAC ABC_COST_SWITCH_TPOW_HE_LEMMA THEN FIRST_ASSUM ACCEPT_TAC;
     MATCH_MP_TAC ABC_COST_SWITCH_TPOW_HU_LEMMA THEN FIRST_ASSUM ACCEPT_TAC;
     UNDISCH_TAC `IMAGE (e:(num->B)->num)
                   (cartesian_product {i:num | i < n} (\i. (J:B->bool)))
                 SUBSET {i:num | i < K}` THEN
     REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]]);;

let ABC_COST_SWITCH_QUAD_LEMMA = prove
 (`!A B C. &0 < A /\ (!m. 2 <= m ==> A * &m * &m <= B * &m + C) ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `(abs B + abs C) / A` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N0 + 2`) THEN
  REWRITE_TAC[ARITH_RULE `2 <= N0 + 2`; GSYM REAL_OF_NUM_ADD] THEN
  ABBREV_TAC `M = &N0 + &2` THEN
  SUBGOAL_THEN `abs B + abs C < A * M` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(abs B + abs C) * M < (A * M) * M` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `B * M <= abs B * M /\ C <= abs C * M` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `C <= abs C /\ abs C * &1 <= abs C * M
                               ==> C <= abs C * M`) THEN
      ASM_SMT_TAC[REAL_LE_LMUL]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_COST_SWITCH_LIMIT_LEMMA = prove
 (`!u t d w lN l2 l3.
        &0 < lN /\ &0 < l2 /\ &0 <= w /\ w <= d /\
        (!m. 2 <= m
             ==> ?n cs. &n * u + w * cs <=
                        &n * t + d * (l3 + &(m * (m + 1)) * l2) /\
                        (&(2 * m * m - 2 * m) - &(m * (m + 1))) * l2 <= cs /\
                        &(m * (m + 1)) * l2 < (&n + &1) * lN)
        ==> u - t <= (d - w) * lN`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
   ABBREV_TAC `x = u - t - (d - w) * lN` THEN
   SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
    [EXPAND_TAC "x" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   MATCH_MP_TAC ABC_COST_SWITCH_QUAD_LEMMA THEN
   MAP_EVERY EXISTS_TAC
    [`x * l2`; `&4 * w * l2 * lN`;
     `x * lN + (d * l3 + (d - w) * lN) * lN`] THEN
   CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
   X_GEN_TAC `m:num` THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `cs:real` STRIP_ASSUME_TAC)) THEN
   SUBGOAL_THEN `&(2 * m * m - 2 * m) = &2 * &m * &m - &2 * &m /\
                 &(m * (m + 1)) = &m * &m + &m`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
    [ASM_SMT_TAC[REAL_OF_NUM_SUB; REAL_OF_NUM_MUL]; ALL_TAC] THEN
   ABBREV_TAC `M = &m` THEN
   SUBGOAL_THEN `w * ((M * M - &3 * M) * l2) <= w * cs` ASSUME_TAC THENL
    [ASM_SMT_TAC[REAL_LE_LMUL]; ALL_TAC] THEN
   SUBGOAL_THEN `(d - w) * ((M * M + M) * l2 - lN) <= (d - w) * (&n * lN)`
   ASSUME_TAC THENL
    [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `&n * x <= d * l3 + &4 * w * M * l2 + (d - w) * lN`
   ASSUME_TAC THENL
    [EXPAND_TAC "x" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `(&n * x) * lN <= (d * l3 + &4 * w * M * l2 + (d - w) * lN) * lN`
   ASSUME_TAC THENL
    [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `x * ((M * M + M) * l2 - lN) <= x * (&n * lN)` ASSUME_TAC THENL
    [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `&0 <= x * l2 * M` ASSUME_TAC THENL
    [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
     ALL_TAC] THEN
   ASM_REAL_ARITH_TAC);;

let ABC_COST_SWITCH_MAX_POW_LEMMA = prove
 (`!N M. 2 <= N /\ 1 <= M ==> ?n. N EXP n <= M /\ M < N EXP (n + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\n. N EXP n <= M` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[EXP];
      EXISTS_TAC `M:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC LT_IMP_LE THEN
      TRANS_TAC LTE_TRANS `2 EXP n` THEN
      REWRITE_TAC[LT_POW2_REFL] THEN
      TRANS_TAC LE_TRANS `N EXP n` THEN
      ASM_REWRITE_TAC[EXP_MONO_LE]];
    ASM_SMT_TAC[]]);;

let ABC_COST_SWITCH_LOG_NUM_LEMMA = prove
 (`!N n. ~(N = 0) ==> log(&(N EXP n)) = &n * log(&N)`,
  ASM_SMT_TAC[REAL_OF_NUM_POW; LOG_POW]);;

let ABC_COST_SWITCH_STEP_LEMMA = prove
 (`!(k:A ring) v (P:plane_price)
    (L:(real^2)layout) (a:real^2) (b:real^2) (c:real^2) (J:B->bool)
    (TT:idx->A) (U:idx->A) (f:idx->B) (g:idx->B) (h:idx->B) u t m.
        rh_plane_price k v P /\ FINITE J /\ 2 <= CARD J /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> f x IN J /\ g x IN J /\ h x IN J) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_at L a f /\ tr_tensor_layout_at L b g /\
        tr_tensor_layout_at L c h /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)
             ==> f x = g x) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x = if f x = h x then TT x else ring_0 k) /\
        P L U = SOME u /\ P L TT = SOME t /\ 2 <= m
        ==> ?n cs. &n * u + tr_tensor_flat_width {a,b,c} * cs <=
                   &n * t + (dist(a,c) + dist(b,c)) *
                            (log(&3) + &(m * (m + 1)) * log(&2)) /\
                   (&(2 * m * m - 2 * m) - &(m * (m + 1))) * log(&2) <= cs /\
                   &(m * (m + 1)) * log(&2) < (&n + &1) * log(&(CARD J))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
               REWRITE_RULE[rh_plane_price]) THEN
   SUBGOAL_THEN `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
                     ==> (U:idx->A) x IN ring_carrier k`
   ASSUME_TAC THENL [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
   MP_TAC(SPEC `m:num` RH_TENSOR_RATE_TRIANGLE_BEHREND) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `S:num->bool` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `FINITE (S:num->bool) /\ ~(S = {})` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [MATCH_MP_TAC FINITE_SUBSET THEN
       EXISTS_TAC `{t:num | t < 2 EXP (m * (m + 1))}` THEN
       ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
       ASM_SMT_TAC[CARD_CLAUSES; EXP_EQ_0]];
     ALL_TAC] THEN
   MP_TAC(SPECL [`CARD(J:B->bool)`; `2 EXP (m * (m + 1))`]
          ABC_COST_SWITCH_MAX_POW_LEMMA) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0] THEN ARITH_TAC;
     DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)] THEN
   EXISTS_TAC `n:num` THEN EXISTS_TAC `log(&(CARD(S:num->bool)))` THEN
   SUBGOAL_THEN `~(CARD(J:B->bool) = 0) /\ ~(CARD(S:num->bool) = 0)`
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[CARD_EQ_0]]; ALL_TAC] THEN
   REPEAT CONJ_TAC THENL
    [MP_TAC(INST [`2 EXP (m * (m + 1))`,`K:num`]
       (SPEC_ALL ABC_COST_SWITCH_POWER_LEMMA)) THEN
     ASM_REWRITE_TAC[] THEN
     UNDISCH_THEN
      `!x y z. x IN S /\ y IN S /\ z IN S /\ x + z = 2 * y ==> x = y`
      (K ALL_TAC) THEN
     ASM_SIMP_TAC[ABC_COST_SWITCH_VAL_TPOW_LEMMA; rh_bot_add; RH_BOT_LE; GSYM REAL_OF_NUM_MUL;
       GSYM REAL_OF_NUM_POW; LOG_MUL; LOG_POW; REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
     MP_TAC(ISPECL [`&(2 EXP (2 * m * m - 2 * m))`;
                    `&(2 EXP (m * (m + 1))) * &(CARD(S:num->bool))`]
            LOG_MONO_LE_IMP) THEN
     ASM_SMT_TAC[REAL_OF_NUM_MUL; EXP_EQ_0; LOG_MUL;
       ABC_COST_SWITCH_LOG_NUM_LEMMA];
     ASM_SMT_TAC[LOG_MONO_LT_IMP; ABC_COST_SWITCH_LOG_NUM_LEMMA;
       REAL_OF_NUM_ADD]]);;

let ABC_COST_COPY_FILTER_BOUND = prove
 (`!(k:A ring) (v:A->real) (P:plane_price)
    (L:(real^2)layout) (a:real^2) (b:real^2) (c:real^2) (J:B->bool)
    (TT:idx->A) (U:idx->A) (f:idx->B) (g:idx->B) (h:idx->B).
        rh_plane_price k v P /\ FINITE J /\ ~(J = {}) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> f x IN J /\ g x IN J /\ h x IN J) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_at L a f /\ tr_tensor_layout_at L b g /\
        tr_tensor_layout_at L c h /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)
             ==> f x = g x) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x = if f x = h x then TT x else ring_0 k)
        ==> rh_bot_le (P L U)
              (rh_bot_add (P L TT)
                 (SOME((dist(a,c) + dist(b,c) - dist(a,b)) / &2 *
                       log(&(CARD J)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
               REWRITE_RULE[rh_plane_price]) THEN
   SUBGOAL_THEN `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
                     ==> (U:idx->A) x IN ring_carrier k`
   ASSUME_TAC THENL [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
   ASM_CASES_TAC `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
                      ==> (U:idx->A) x = ring_0 k` THENL
    [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RH_BOT_LE]; ALL_TAC] THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC o
                 REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
   SUBGOAL_THEN
    `(P:plane_price) L U =
     SOME(rh_flex_price_real P L U) /\
     P L TT = SOME(rh_flex_price_real P L TT)`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL]; ALL_TAC] THEN
   ABBREV_TAC `u = rh_flex_price_real (P:plane_price) L U` THEN
   ABBREV_TAC `t = rh_flex_price_real (P:plane_price) L TT` THEN
   ASM_REWRITE_TAC[rh_bot_add; RH_BOT_LE] THEN
  ASM_CASES_TAC `CARD(J:B->bool) <= 1` THENL
    [SUBGOAL_THEN `CARD(J:B->bool) = 1` SUBST1_TAC THENL
      [ASM_SMT_TAC[CARD_EQ_0]; ALL_TAC] THEN
     REWRITE_TAC[LOG_1; REAL_MUL_RZERO; REAL_ADD_RID] THEN
     MP_TAC(ISPEC `J:B->bool` CARD_LE_1) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_TAC `j0:B`) THEN
     SUBGOAL_THEN `rh_bot_le ((P:plane_price) L U) (P L TT)` MP_TAC THENL
      [TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL THEN
       EXISTS_TAC `\x:idx. x` THEN ASM_SMT_TAC[tr_tensor_layout_local];
       ASM_REWRITE_TAC[RH_BOT_LE]];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `u - t <= ((dist(a:real^2,c) + dist(b,c)) - tr_tensor_flat_width {a,b,c}) *
              log(&(CARD(J:B->bool)))`
   MP_TAC THENL
    [MATCH_MP_TAC ABC_COST_SWITCH_LIMIT_LEMMA THEN
     MAP_EVERY EXISTS_TAC [`log(&2)`; `log(&3)`] THEN
     REPEAT CONJ_TAC THENL
      [ASM_SMT_TAC[LOG_POS_LT];
       MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC;
       REWRITE_TAC[TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE; tr_tensor_perim3; dist] THEN NORM_ARITH_TAC;
       REWRITE_TAC[TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE; tr_tensor_perim3; dist] THEN NORM_ARITH_TAC;
       ASM_SMT_TAC[ABC_COST_SWITCH_STEP_LEMMA]];
     ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_WIDTH_TRIANGLE; tr_tensor_perim3; DIST_SYM]]);;
