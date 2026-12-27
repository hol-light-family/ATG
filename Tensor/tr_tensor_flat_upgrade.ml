(* ========================================================================= *)
(* Relays between tensors on plane layouts (kernels with integer entries, a  *)
(* TP budget and an amplification bound, both in bits), closed under         *)
(* composition, products and powers; readiness (powers relay to a robust     *)
(* target priced exactly by every tight profile); the cap relay of a step    *)
(* (add a site to a shared label and extract a wire, paying the triangle     *)
(* cost plus any epsilon per copy: TR_TENSOR_FLAT_CAP_STEP_RELAY); and the   *)
(* main result: a tight profile has overhead equal to the mean width on      *)
(* every finite set of points (TR_TENSOR_FLAT_PROFILE_TIGHT_OVERHEAD).       *)
(*                                                                           *)
(*   tr_tensor_flat_reso A                the format of A is not empty       *)
(*   tr_tensor_flat_reso_mul A B, _pi J f, _pow A n                          *)
(*                                        products and powers                *)
(*   tr_tensor_flat_reso_price rho A      the price of A for rho             *)
(*   tr_tensor_flat_reso_ints             the integers in C                  *)
(*   tr_tensor_flat_reso_relay A B p b k  k is a relay from A to B with      *)
(*                                        budget p and amplification b       *)
(*   tr_tensor_flat_reso_gives A B p b    there is such a relay              *)
(*   tr_tensor_flat_reso_done A p         A is a target that every tight     *)
(*                                        profile prices at &2 rpow p        *)
(*   tr_tensor_flat_reso_ready A p b      the powers of A relay to the       *)
(*                                        powers of such a target            *)
(*   tr_tensor_flat_cap_label s Iz        the shared label on s              *)
(*   tr_tensor_flat_cap_edge a b Iz       the wire from a to b               *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_flat_profile.ml).               *)
(* - A tensor on a plane layout is a pair A = (L,TT) of type                 *)
(*   (real^2)layout # (idx->complex): the layout is FST A and the tensor is  *)
(*   SND A, only the values of SND A on the format matter, and               *)
(*   tr_tensor_flat_reso A says that the format of FST A is not empty.       *)
(*   Theorems have this hypothesis where the proofs use it (prices of        *)
(*   profiles); the relay calculus holds without it.                         *)
(* - tr_tensor_flat_reso_mul A B, tr_tensor_flat_reso_pi J f (J a finite     *)
(*   set of any type) and tr_tensor_flat_reso_pow A n are the pairs of the   *)
(*   product layouts and tensors; the layout of tr_tensor_flat_reso_pow A n  *)
(*   is tr_tensor_layout_pow (FST A) n and its tensor is                     *)
(*   tr_tensor_tpow complex_ring (SND A) n (the pi over the numbers below    *)
(*   n). tr_tensor_flat_reso_price rho A is rho (FST A) (SND A) for a        *)
(*   profile rho.                                                            *)
(* - A relay is a kernel k:idx->complex with the predicate                   *)
(*   tr_tensor_flat_reso_relay, a conjunction of four conditions: the        *)
(*   entries are integers, the kernel has the TP budget p, the               *)
(*   amplification is at most b, and k sends SND A to SND B. The entry of k  *)
(*   at x, y is k (ixpair x y). The conditions on the entries, the           *)
(*   amplification and the sending quantify over the formats; the sums are   *)
(*   sum and vsum over the formats. tr_tensor_flat_reso_gives is the         *)
(*   existence of k.                                                         *)
(* - tr_tensor_flat_reso_ints is the set of the Cx(real_of_int c).           *)
(* - tr_tensor_flat_reso_done A p: that A is a target is                     *)
(*   tr_tensor_is_target (FST A) (SND A) p                                   *)
(*   (Tensor/tr_tensor_robust_spec.ml), and the tight profiles are the       *)
(*   profiles rho with tr_tensor_flat_profile_tight rho.                     *)
(*   tr_tensor_flat_reso_ready: the witness B needs no conjunct              *)
(*   tr_tensor_flat_reso B, since tr_tensor_flat_reso_done B q implies a     *)
(*   nonempty format (TR_TENSOR_FLAT_RESO_DONE_RESO, by                      *)
(*   TR_TENSOR_IS_TARGET_NONEMPTY); eventually is ?N. !n. N <= n.            *)
(* - tr_tensor_flat_cap_label s Iz and tr_tensor_flat_cap_edge a b Iz: s is  *)
(*   a finite set of points and the alphabet is a finite nonempty set Iz of  *)
(*   idx; one bit is ixnums 2 and n letters of Iz are ixpow Iz n. The label  *)
(*   is the pair of tr_tensor_flat_sh s Iz and                               *)
(*   tr_tensor_shared complex_ring s, the edge is the pair of                *)
(*   tr_tensor_layout_wire a b Iz and tr_tensor_wire complex_ring.           *)
(* - A mask is a test with tr_tensor_flat_cap_mask a b c Iz p test           *)
(*   (Tensor/tr_tensor_flat_mask.ml); TR_TENSOR_FLAT_CAP_GRAFT takes the     *)
(*   alphabet of the output index as a finite set Iz of any type and the     *)
(*   filter m as a bool-valued function.                                     *)
(* - TR_TENSOR_FLAT_CAP_READY: the amplification, 10 times the bits of the   *)
(*   labellings of s by Iz, is written                                       *)
(*   &10 * &(CARD s) * tr_tensor_bits Iz (equal by TR_TENSOR_BITS_FUN).      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 73 of the 74 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_flat_profile.ml";;
needs "Tensor/tr_tensor_flat_mask.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
needs "Tensor/tr_tensor_robust_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tensors on layouts and their products.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_reso = new_definition
 `tr_tensor_flat_reso (A:(real^2)layout#(idx->complex)) <=>
    ~(tr_tensor_layout_fmt (FST A) = {})`;;

let tr_tensor_flat_reso_mul = new_definition
 `tr_tensor_flat_reso_mul (A:(real^2)layout#(idx->complex))
                          (B:(real^2)layout#(idx->complex)) =
    (tr_tensor_layout_prod (FST A) (FST B),
     tr_tensor_tmul complex_ring (SND A) (SND B))`;;

let tr_tensor_flat_reso_pi = new_definition
 `tr_tensor_flat_reso_pi (J:I->bool)
                         (f:I->(real^2)layout#(idx->complex)) =
    (tr_tensor_layout_pi J (\i. FST (f i)),
     tr_tensor_tpi complex_ring J (\i. SND (f i)))`;;

let tr_tensor_flat_reso_pow = new_definition
 `tr_tensor_flat_reso_pow (A:(real^2)layout#(idx->complex)) n =
    (tr_tensor_layout_pow (FST A) n,
     tr_tensor_tpow complex_ring (SND A) n)`;;

let tr_tensor_flat_reso_price = new_definition
 `tr_tensor_flat_reso_price (rho:(real^2)layout->(idx->complex)->real)
                            (A:(real^2)layout#(idx->complex)) =
    rho (FST A) (SND A)`;;

let tr_tensor_flat_reso_ints = new_definition
 `tr_tensor_flat_reso_ints = IMAGE (\c:int. Cx(real_of_int c)) (:int)`;;

(* ------------------------------------------------------------------------- *)
(* Relays.                                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_reso_relay = new_definition
 `tr_tensor_flat_reso_relay (A:(real^2)layout#(idx->complex))
                            (B:(real^2)layout#(idx->complex))
                            (p:real) (b:real) (k:idx->complex) <=>
    (!x y. x IN tr_tensor_layout_fmt (FST A) /\
           y IN tr_tensor_layout_fmt (FST B)
           ==> k (ixpair x y) IN tr_tensor_flat_reso_ints) /\
    tr_tensor_tp dist (tr_tensor_layout_prod (FST A) (FST B)) k p /\
    (!x. x IN tr_tensor_layout_fmt (FST A)
         ==> sum (tr_tensor_layout_fmt (FST B)) (\y. norm (k (ixpair x y)))
             <= &2 rpow b) /\
    (!y. y IN tr_tensor_layout_fmt (FST B)
         ==> vsum (tr_tensor_layout_fmt (FST A))
                  (\x. SND A x * k (ixpair x y)) = SND B y)`;;

let tr_tensor_flat_reso_gives = new_definition
 `tr_tensor_flat_reso_gives (A:(real^2)layout#(idx->complex))
                            (B:(real^2)layout#(idx->complex))
                            (p:real) (b:real) <=>
    ?k. tr_tensor_flat_reso_relay A B p b k`;;

let TR_TENSOR_FLAT_RESO_GIVES_MONO = prove
 (`!(A:(real^2)layout#(idx->complex)) B p q b c.
        tr_tensor_flat_reso_gives A B p b /\ p <= q /\ b <= c
        ==> tr_tensor_flat_reso_gives A B q c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_flat_reso_gives; tr_tensor_flat_reso_relay] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:idx->complex` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `k:idx->complex` THEN ASM_SMT_TAC[TR_TENSOR_TP_MONO; REAL_LE_TRANS; RPOW_MONO_LE]);;

let TR_TENSOR_FLAT_UPG_INTS = prove
 (`!z. z IN tr_tensor_flat_reso_ints <=> ?c:int. z = Cx(real_of_int c)`,
  REWRITE_TAC[tr_tensor_flat_reso_ints; IN_IMAGE; IN_UNIV] THEN MESON_TAC[]);;

let TR_TENSOR_FLAT_UPG_INTS_01 = prove
 (`Cx(&0) IN tr_tensor_flat_reso_ints /\ Cx(&1) IN tr_tensor_flat_reso_ints`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_UPG_INTS; int_of_num_th]);;

let TR_TENSOR_FLAT_UPG_INTS_MUL = prove
 (`!x y. x IN tr_tensor_flat_reso_ints /\ y IN tr_tensor_flat_reso_ints
         ==> x * y IN tr_tensor_flat_reso_ints`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_UPG_INTS; int_mul_th; CX_MUL]);;

let TR_TENSOR_FLAT_UPG_INTS_VSUM = prove
 (`!(s:A->bool) f.
        FINITE s /\ (!i. i IN s ==> f i IN tr_tensor_flat_reso_ints)
        ==> vsum s f IN tr_tensor_flat_reso_ints`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; TR_TENSOR_FLAT_UPG_INTS_01; TR_TENSOR_FLAT_UPG_INTS;
    int_add_th; CX_ADD]);;

let TR_TENSOR_FLAT_UPG_INTS_CPRODUCT = prove
 (`!(s:A->bool) f.
        FINITE s /\ (!i. i IN s ==> f i IN tr_tensor_flat_reso_ints)
        ==> cproduct s f IN tr_tensor_flat_reso_ints`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; CPRODUCT_CLAUSES; TR_TENSOR_FLAT_UPG_INTS_01;
    TR_TENSOR_FLAT_UPG_INTS_MUL]);;

let TR_TENSOR_FLAT_UPG_COND_INTS = prove
 (`!p. (if p then Cx(&1) else Cx(&0)) IN tr_tensor_flat_reso_ints`,
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[TR_TENSOR_FLAT_UPG_INTS_01]);;

let TR_TENSOR_FLAT_UPG_RPOW_0 = prove
 (`&2 rpow &0 = &1`,
  REWRITE_TAC[RPOW_POW; real_pow]);;

let TR_TENSOR_FLAT_UPG_SUM_DELTA = prove
 (`!(s:A->bool) a. sum s (\y. norm(if a = y then Cx(&1) else Cx(&0))) =
                   if a IN s then &1 else &0`,
  REPEAT GEN_TAC THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[COND_RAND; COMPLEX_NORM_CX; REAL_ABS_NUM])) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
  REWRITE_TAC[SUM_DELTA]);;

let TR_TENSOR_FLAT_RESO_GIVES_PUSH = prove
 (`!(A:(real^2)layout#(idx->complex)) B.
        tr_tensor_flat_push complex_ring (FST A) (SND A) (FST B) (SND B)
        ==> tr_tensor_flat_reso_gives A B (&0) (&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_TENSOR_FLAT_PUSH_FORMULA)) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:idx->idx` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_flat_reso_gives; tr_tensor_flat_reso_relay] THEN
  EXISTS_TAC `\z. if (f:idx->idx) (ixfst z) = ixsnd z then Cx(&1) else Cx(&0)` THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_TENSOR_FLAT_UPG_COND_INTS] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_TP THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ_CX THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_SND; TR_TENSOR_LAYOUT_LOCAL_COMP;
      TR_TENSOR_LAYOUT_LOCAL_FST];
    ASM_SMT_TAC[TR_TENSOR_FLAT_UPG_SUM_DELTA; TR_TENSOR_FLAT_UPG_RPOW_0];
    ASM_SMT_TAC[COMPLEX_RING_SUM; TR_TENSOR_LAYOUT_FINITE]]);;

let TR_TENSOR_FLAT_UPG_PUSH_INV = prove
 (`!(A:(real^2)layout#(idx->complex)) B e e'.
     tr_tensor_layout_local (FST A) (FST B) e /\
     (!x. x IN tr_tensor_layout_fmt (FST A)
          ==> e x IN tr_tensor_layout_fmt (FST B) /\ e' (e x) = x) /\
     (!y. y IN tr_tensor_layout_fmt (FST B)
          ==> e' y IN tr_tensor_layout_fmt (FST A) /\ e (e' y) = y) /\
     (!x. x IN tr_tensor_layout_fmt (FST A) ==> SND A x = SND B (e x))
     ==> tr_tensor_flat_push complex_ring (FST A) (SND A) (FST B) (SND B)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_flat_push] THEN
  EXISTS_TAC `e:idx->idx` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[COMPLEX_RING_SUM; TR_TENSOR_LAYOUT_FINITE; COMPLEX_RING_CLAUSES] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`e:idx->idx`; `e':idx->idx`] THEN ASM_SIMP_TAC[]);;

let TR_TENSOR_FLAT_RESO_GIVES_EQUIV = prove
 (`!(A:(real^2)layout#(idx->complex)) B e.
        BIJ e (tr_tensor_layout_fmt (FST A)) (tr_tensor_layout_fmt (FST B)) /\
        tr_tensor_layout_local (FST A) (FST B) e /\
        (!x. x IN tr_tensor_layout_fmt (FST A) ==> SND A x = SND B (e x))
        ==> tr_tensor_flat_reso_gives A B (&0) (&0) /\
            tr_tensor_flat_reso_gives B A (&0) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e':idx->idx` STRIP_ASSUME_TAC o
    MATCH_MP TR_TENSOR_FLAT_PROFILE_BIJ_INVERSE) THEN
  ASM_SMT_TAC[BIJ; INJ; TR_TENSOR_FLAT_RESO_GIVES_PUSH; TR_TENSOR_FLAT_UPG_PUSH_INV;
    TR_TENSOR_LAYOUT_LOCAL_SYMM]);;

let TR_TENSOR_FLAT_RESO_GIVES_REFL = prove
 (`!A:(real^2)layout#(idx->complex). tr_tensor_flat_reso_gives A A (&0) (&0)`,
  GEN_TAC THEN MP_TAC(ISPECL [`A:(real^2)layout#(idx->complex)`;
    `A:(real^2)layout#(idx->complex)`; `\x:idx. x`] TR_TENSOR_FLAT_RESO_GIVES_EQUIV) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_ID; BIJ; INJ; SURJ] THEN MESON_TAC[]);;

let TR_TENSOR_FLAT_RESO_GIVES_PRICE_LE = prove
 (`!rho (A:(real^2)layout#(idx->complex)) B p b.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_good rho /\
        tr_tensor_flat_reso A /\ tr_tensor_flat_reso B /\
        tr_tensor_flat_reso_gives A B p b
        ==> tr_tensor_flat_reso_price rho B <=
            tr_tensor_flat_reso_price rho A * &2 rpow p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_flat_reso; tr_tensor_flat_reso_price;
              tr_tensor_flat_reso_gives; tr_tensor_flat_reso_relay] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `LA = FST(A:(real^2)layout#(idx->complex))` THEN
  ABBREV_TAC `LB = FST(B:(real^2)layout#(idx->complex))` THEN
  ABBREV_TAC `TA = SND(A:(real^2)layout#(idx->complex))` THEN
  ABBREV_TAC `TB = SND(B:(real^2)layout#(idx->complex))` THEN
  TRANS_TAC REAL_LE_TRANS
   `(rho:(real^2)layout->(idx->complex)->real) LA TA *
    rho (tr_tensor_layout_prod LA LB) k` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; TR_TENSOR_FLAT_PROFILE_NONNEG;
               TR_TENSOR_FLAT_PROFILE_GOOD_TP; TR_TENSOR_LAYOUT_REL_PROD;
                 TR_BASIC_IXPROD_EQ_EMPTY] THEN
  W(MP_TAC o PART_MATCH (rand o rand) TR_TENSOR_FLAT_PROFILE_MUL o rand o snd) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_EQ_EMPTY] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_MONO THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_EQ_EMPTY] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\y. ring_sum complex_ring (tr_tensor_layout_fmt (LA:(real^2)layout))
                    (\z. ring_mul complex_ring
                           (tr_tensor_tmul complex_ring TA k
                              ((\w. ixpair (ixsnd w) (ixpair (ixsnd w) (ixfst w)))
                               (ixpair y z)))
                           ((\w:idx. Cx(&1)) (ixpair y z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_PULL_CONTRACT THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN CONJ_TAC THENL
     [TR_TENSOR_LAYOUT_LOCAL_TAC;
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES; IN_UNIV]];
    ASM_SIMP_TAC[COMPLEX_RING_SUM; TR_TENSOR_LAYOUT_FINITE; COMPLEX_RING_CLAUSES;
      TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR; COMPLEX_MUL_RID]]);;

let TR_TENSOR_FLAT_UPG_SUM_IXPROD = prove
 (`!X Y (H:idx->real).
     FINITE X /\ FINITE Y
     ==> sum (ixprod X Y) H = sum X (\x. sum Y (\y. H (ixpair x y)))`,
  MATCH_ACCEPT_TAC TR_BASIC_SUM_IXPROD);;

let TR_TENSOR_FLAT_UPG_PRODUCT_SUM_IXPI = prove
 (`!(J:B->bool) (C:B->idx->bool) (h:B->idx->real).
     FINITE J /\ (!i. i IN J ==> FINITE (C i))
     ==> product J (\i. sum (C i) (h i)) =
         sum (ixpi J C) (\z. product J (\i. h i (ixapp J z i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `J:B->bool`; `C:B->idx->bool`; `h:B->idx->real`]
    TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
  ASM_REWRITE_TAC[REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV]);;

let TR_TENSOR_FLAT_UPG_CPRODUCT_VSUM_IXPI = prove
 (`!(J:B->bool) (C:B->idx->bool) (h:B->idx->complex).
     FINITE J /\ (!i. i IN J ==> FINITE (C i))
     ==> cproduct J (\i. vsum (C i) (h i)) =
         vsum (ixpi J C) (\z. cproduct J (\i. h i (ixapp J z i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `J:B->bool`; `C:B->idx->bool`; `h:B->idx->complex`]
    TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; COMPLEX_RING_PRODUCT; COMPLEX_RING_CLAUSES; IN_UNIV;
               TR_BASIC_FINITE_IXPI]);;

let TR_TENSOR_FLAT_RESO_GIVES_SUM_AMP = prove
 (`!(A:(real^2)layout#(idx->complex)) B p b k (f:idx->complex).
        tr_tensor_flat_reso_relay A B p b k
        ==> sum (tr_tensor_layout_fmt (FST B))
                (\y. norm (vsum (tr_tensor_layout_fmt (FST A))
                                (\x. f x * k (ixpair x y))))
            <= sum (tr_tensor_layout_fmt (FST A)) (\x. norm (f x)) *
               &2 rpow b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_reso_relay] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (tr_tensor_layout_fmt (FST(B:(real^2)layout#(idx->complex))))
      (\y. sum (tr_tensor_layout_fmt (FST(A:(real^2)layout#(idx->complex))))
             (\x. norm ((f:idx->complex) x) * norm ((k:idx->complex) (ixpair x y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE; COMPLEX_NORM_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_RMUL; SUM_LE; TR_TENSOR_LAYOUT_FINITE; SUM_LMUL; REAL_LE_LMUL;
    NORM_POS_LE]);;

let TR_TENSOR_FLAT_RESO_GIVES_TRANS = prove
 (`!(A:(real^2)layout#(idx->complex)) B C p q b c.
        tr_tensor_flat_reso_gives A B p b /\
        tr_tensor_flat_reso_gives B C q c
        ==> tr_tensor_flat_reso_gives A C (p + q) (b + c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`LA:(real^2)layout`; `TA:idx->complex`;
                       `LB:(real^2)layout`; `TB:idx->complex`;
                       `LC:(real^2)layout`; `TC_r:idx->complex`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_reso_gives] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `r:idx->complex`)
                             (X_CHOOSE_TAC `s:idx->complex`)) THEN
  EXISTS_TAC `\z. vsum (tr_tensor_layout_fmt (LB:(real^2)layout))
                    (\y. (r:idx->complex) (ixpair (ixfst z) y) *
                         (s:idx->complex) (ixpair y (ixsnd z)))` THEN
  FIRST_ASSUM(LABEL_TAC "amp" o REWRITE_RULE[FST; SND] o
    MATCH_MP TR_TENSOR_FLAT_RESO_GIVES_SUM_AMP o
    check (can (find_term ((=) `s:idx->complex`)) o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_flat_reso_relay; FST; SND]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[tr_tensor_flat_reso_relay; TR_BASIC_IXPAIR] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_UPG_INTS_VSUM; TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_FLAT_UPG_INTS_MUL];
    MP_TAC(ISPECL [`dist:real^2#real^2->real`;
                   `tr_tensor_layout_prod LA LB:(real^2)layout`;
                   `tr_tensor_layout_prod LB LC:(real^2)layout`;
                   `r:idx->complex`; `s:idx->complex`; `p:real`; `q:real`]
      TR_TENSOR_TP_TMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPECL
      [`tr_tensor_layout_prod (tr_tensor_layout_prod LA LC) LB:(real^2)layout`;
       `\w. ixpair (ixpair (ixfst (ixfst w)) (ixsnd w))
                   (ixpair (ixsnd w) (ixsnd (ixfst w)))`] o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_TENSOR_TP_PULL)) THEN
    ANTS_TAC THENL [TR_TENSOR_LAYOUT_LOCAL_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_TP_CONTRACT) THEN
    REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR; COMPLEX_RING_CLAUSES];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    USE_THEN "amp" (MP_TAC o SPEC `\y:idx. (r:idx->complex) (ixpair x y)`) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    ASM_SMT_TAC[RPOW_ADD; REAL_LE_RMUL; RPOW_POS_LE];
    X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (tr_tensor_layout_fmt (LB:(real^2)layout))
        (\y. (TB:idx->complex) y * (s:idx->complex) (ixpair y z))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `vsum (tr_tensor_layout_fmt (LB:(real^2)layout))
        (\y. vsum (tr_tensor_layout_fmt (LA:(real^2)layout))
               (\x. (TA:idx->complex) x * (r:idx->complex) (ixpair x y)) *
             (s:idx->complex) (ixpair y z))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL;
               TR_TENSOR_LAYOUT_FINITE] THEN
      W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhand o snd) THEN
      SIMP_TAC[TR_TENSOR_LAYOUT_FINITE] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC];
      MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]]]);;

let TR_TENSOR_FLAT_RESO_GIVES_PRE = prove
 (`!(A:(real^2)layout#(idx->complex)) B C p b.
        tr_tensor_flat_reso_gives B C p b /\
        tr_tensor_flat_reso_gives A B (&0) (&0)
        ==> tr_tensor_flat_reso_gives A C p b`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_GIVES_TRANS]);;

let TR_TENSOR_FLAT_RESO_GIVES_POST = prove
 (`!(A:(real^2)layout#(idx->complex)) B C p b.
        tr_tensor_flat_reso_gives A B p b /\
        tr_tensor_flat_reso_gives B C (&0) (&0)
        ==> tr_tensor_flat_reso_gives A C p b`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_GIVES_TRANS]);;

let TR_TENSOR_FLAT_UPG_VSUM_MUL_VSUM = prove
 (`!(X:A->bool) (Y:B->bool) f g.
     FINITE X /\ FINITE Y
     ==> vsum X f * vsum Y g = vsum X (\x. vsum Y (\y. f x * g y))`,
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL]);;

let TR_TENSOR_FLAT_UPG_SUM_MUL_SUM = prove
 (`!(X:A->bool) (Y:B->bool) f g.
     sum X f * sum Y g = sum X (\x. sum Y (\y. f x * g y))`,
  REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_RMUL]);;

let TR_TENSOR_FLAT_RESO_GIVES_MUL = prove
 (`!(A:(real^2)layout#(idx->complex)) B C D p q b c.
        tr_tensor_flat_reso_gives A B p b /\
        tr_tensor_flat_reso_gives C D q c
        ==> tr_tensor_flat_reso_gives (tr_tensor_flat_reso_mul A C)
              (tr_tensor_flat_reso_mul B D) (p + q) (b + c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`LA:(real^2)layout`; `TA:idx->complex`;
                       `LB:(real^2)layout`; `TB:idx->complex`;
                       `LC:(real^2)layout`; `TC_r:idx->complex`;
                       `LD:(real^2)layout`; `TD:idx->complex`] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_flat_reso_gives; tr_tensor_flat_reso_mul] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `r:idx->complex`)
                             (X_CHOOSE_TAC `s:idx->complex`)) THEN
  EXISTS_TAC `\u. (r:idx->complex) (ixpair (ixfst (ixfst u)) (ixfst (ixsnd u))) *
                  (s:idx->complex) (ixpair (ixsnd (ixfst u)) (ixsnd (ixsnd u)))` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_flat_reso_relay; FST; SND]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[tr_tensor_flat_reso_relay; TR_BASIC_IXPAIR;
              TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; TR_TENSOR_FLAT_UPG_INTS_MUL];
    MATCH_MP_TAC TR_TENSOR_TP_PULL_CONGR THEN MAP_EVERY EXISTS_TAC
     [`tr_tensor_layout_prod (tr_tensor_layout_prod LA LB)
                             (tr_tensor_layout_prod LC LD):(real^2)layout`;
      `tr_tensor_tmul complex_ring (r:idx->complex) s`;
      `\u. ixpair (ixpair (ixfst (ixfst u)) (ixfst (ixsnd u)))
                  (ixpair (ixsnd (ixfst u)) (ixsnd (ixsnd u)))`] THEN
    ASM_SIMP_TAC[TR_TENSOR_TP_TMUL; TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR;
                 COMPLEX_RING_CLAUSES] THEN TR_TENSOR_LAYOUT_LOCAL_TAC;
    MAP_EVERY X_GEN_TAC [`x1:idx`; `x2:idx`] THEN STRIP_TAC THEN
    SIMP_TAC[TR_TENSOR_FLAT_UPG_SUM_IXPROD; TR_TENSOR_LAYOUT_FINITE; TR_BASIC_IXPAIR;
      COMPLEX_NORM_MUL; GSYM TR_TENSOR_FLAT_UPG_SUM_MUL_SUM] THEN
    ASM_SMT_TAC[RPOW_ADD; REAL_LE_MUL2; SUM_POS_LE; NORM_POS_LE];
    MAP_EVERY X_GEN_TAC [`y1:idx`; `y2:idx`] THEN STRIP_TAC THEN
    SIMP_TAC[TR_TENSOR_VSUM_IXPROD_LEMMA; TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_TMUL_APPLY;
      TR_BASIC_IXPAIR; COMPLEX_RING_CLAUSES] THEN
    TRANS_TAC EQ_TRANS
     `vsum (tr_tensor_layout_fmt (LA:(real^2)layout))
         (\x. (TA:idx->complex) x * (r:idx->complex) (ixpair x y1)) *
      vsum (tr_tensor_layout_fmt (LC:(real^2)layout))
         (\x. (TC_r:idx->complex) x * (s:idx->complex) (ixpair x y2))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[TR_TENSOR_FLAT_UPG_VSUM_MUL_VSUM; TR_TENSOR_LAYOUT_FINITE] THEN
      REPEAT(MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[]) THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[]]]);;

let TR_TENSOR_FLAT_RESO_GIVES_CARRY = prove
 (`!(A:(real^2)layout#(idx->complex)) B C p b.
        tr_tensor_flat_reso_gives A B p b
        ==> tr_tensor_flat_reso_gives (tr_tensor_flat_reso_mul A C)
              (tr_tensor_flat_reso_mul B C) p b`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_GIVES_MUL; TR_TENSOR_FLAT_RESO_GIVES_REFL; REAL_ADD_RID]);;

let TR_TENSOR_FLAT_RESO_GIVES_PI = prove
 (`!(J:I->bool) (f:I->(real^2)layout#(idx->complex)) g P S.
        FINITE J /\
        (!i. i IN J ==> tr_tensor_flat_reso_gives (f i) (g i) (P i) (S i))
        ==> tr_tensor_flat_reso_gives (tr_tensor_flat_reso_pi J f)
              (tr_tensor_flat_reso_pi J g) (sum J P) (sum J S)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `r:I->idx->complex` o
     REWRITE_RULE[tr_tensor_flat_reso_gives; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  REWRITE_TAC[tr_tensor_flat_reso_gives] THEN
  EXISTS_TAC `\z. cproduct (J:I->bool)
                    (\i. (r:I->idx->complex) i
                           (ixpair (ixapp J (ixfst z) i) (ixapp J (ixsnd z) i)))` THEN
  ASM_SIMP_TAC[tr_tensor_flat_reso_relay; tr_tensor_flat_reso_pi; TR_BASIC_IXPAIR;
    TR_TENSOR_LAYOUT_REL_PI] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_flat_reso_relay]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_UPG_INTS_CPRODUCT; TR_BASIC_IXAPP_IN_IXPI];
    MATCH_MP_TAC TR_TENSOR_TP_PULL_CONGR THEN MAP_EVERY EXISTS_TAC
     [`tr_tensor_layout_pi (J:I->bool)
         (\i. tr_tensor_layout_prod (FST((f:I->(real^2)layout#(idx->complex)) i))
                                    (FST((g:I->(real^2)layout#(idx->complex)) i)))`;
      `tr_tensor_tpi complex_ring (J:I->bool) (r:I->idx->complex)`;
      `\z. ixfun (J:I->bool) (\i. ixpair (ixapp J (ixfst z) i) (ixapp J (ixsnd z) i))`] THEN
    ASM_SIMP_TAC[TR_TENSOR_TP_TPI; CONJUNCT2 TR_TENSOR_TPI_APPLY; COMPLEX_RING_PRODUCT;
      tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI_FUN; TR_TENSOR_LAYOUT_REL_PROD_PAIR] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NORM_CPRODUCT] THEN
    MP_TAC(ISPECL [`J:I->bool`;
      `\i:I. tr_tensor_layout_fmt (FST((g:I->(real^2)layout#(idx->complex)) i))`;
      `\(i:I) (y:idx). norm((r:I->idx->complex) i (ixpair (ixapp J x i) y))`]
      TR_TENSOR_FLAT_UPG_PRODUCT_SUM_IXPI) THEN
    ASM_SMT_TAC[TR_TENSOR_PRICE_SUMS_RPOW_SUM_LEMMA; PRODUCT_LE; SUM_POS_LE; NORM_POS_LE;
      TR_TENSOR_LAYOUT_FINITE; TR_BASIC_IXAPP_IN_IXPI];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CONJUNCT1 TR_TENSOR_TPI_APPLY; COMPLEX_RING_PRODUCT;
                 GSYM CPRODUCT_MUL] THEN
    MP_TAC(ISPECL [`J:I->bool`;
      `\i:I. tr_tensor_layout_fmt (FST((f:I->(real^2)layout#(idx->complex)) i))`;
      `\(i:I) (xi:idx). SND((f:I->(real^2)layout#(idx->complex)) i) xi *
                        (r:I->idx->complex) i (ixpair xi (ixapp J y i))`]
      TR_TENSOR_FLAT_UPG_CPRODUCT_VSUM_IXPI) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; CPRODUCT_EQ; TR_BASIC_IXAPP_IN_IXPI]]);;

let TR_TENSOR_FLAT_UPG_POW_PI = prove
 (`!(A:(real^2)layout#(idx->complex)) n.
     tr_tensor_flat_reso_pow A n = tr_tensor_flat_reso_pi {i:num | i < n} (\i. A)`,
  REWRITE_TAC[tr_tensor_flat_reso_pow; tr_tensor_flat_reso_pi;
              tr_tensor_layout_pow; tr_tensor_tpow]);;

let TR_TENSOR_FLAT_RESO_GIVES_POW0 = prove
 (`!(A:(real^2)layout#(idx->complex)) B n.
        tr_tensor_flat_reso_gives A B (&0) (&0)
        ==> tr_tensor_flat_reso_gives (tr_tensor_flat_reso_pow A n)
              (tr_tensor_flat_reso_pow B n) (&0) (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_FLAT_UPG_POW_PI] THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_GIVES_PI; FINITE_NUMSEG_LT; SUM_0]);;

let TR_TENSOR_FLAT_UPG_UNZIP_BIJ = prove
 (`!(J:B->bool) X Y.
     FINITE J
     ==> BIJ (\u. ixpair (ixfun J (\i. ixfst (ixapp J u i)))
                         (ixfun J (\i. ixsnd (ixapp J u i))))
             (ixpi J (\i. ixprod (X i) (Y i)))
             (ixprod (ixpi J X) (ixpi J Y))`,
  REPEAT STRIP_TAC THEN
  TR_IX_BIJ_TAC
   `\p. ixfun (J:B->bool)
          (\i. ixpair (ixapp J (ixfst p) i) (ixapp J (ixsnd p) i))`);;

let TR_TENSOR_FLAT_UPG_UNZIP_LOCAL = prove
 (`!(J:B->bool) (D:B->(S)layout) (E:B->(S)layout).
     FINITE J
     ==> tr_tensor_layout_local (tr_tensor_layout_pi J (\i. tr_tensor_layout_prod (D i) (E i)))
           (tr_tensor_layout_prod (tr_tensor_layout_pi J D) (tr_tensor_layout_pi J E))
           (\u. ixpair (ixfun J (\i. ixfst (ixapp J u i)))
                       (ixfun J (\i. ixsnd (ixapp J u i))))`,
  ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD_PAIR; TR_TENSOR_LAYOUT_REL_PI_FUN;
    TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_PROD]);;

let TR_TENSOR_FLAT_RESO_GIVES_FOLD_MUL = prove
 (`!(A:(real^2)layout#(idx->complex)) B n.
        tr_tensor_flat_reso_gives
          (tr_tensor_flat_reso_mul (tr_tensor_flat_reso_pow A n)
                                   (tr_tensor_flat_reso_pow B n))
          (tr_tensor_flat_reso_pow (tr_tensor_flat_reso_mul A B) n)
          (&0) (&0)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`LA:(real^2)layout`; `TA:idx->complex`;
                       `LB:(real^2)layout`; `TB:idx->complex`; `n:num`] THEN
  MP_TAC(ISPECL
   [`tr_tensor_flat_reso_pow (tr_tensor_flat_reso_mul (LA,TA) (LB,TB)) n`;
    `tr_tensor_flat_reso_mul (tr_tensor_flat_reso_pow (LA,TA) n)
                             (tr_tensor_flat_reso_pow (LB,TB) n)`;
    `\u. ixpair (ixfun {i:num | i < n} (\i. ixfst (ixapp {i:num | i < n} u i)))
                (ixfun {i:num | i < n} (\i. ixsnd (ixapp {i:num | i < n} u i)))`]
    TR_TENSOR_FLAT_RESO_GIVES_EQUIV) THEN
  REWRITE_TAC[tr_tensor_flat_reso_pow; tr_tensor_flat_reso_mul] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_POW; ixpow;
    TR_TENSOR_FLAT_UPG_UNZIP_BIJ; FINITE_NUMSEG_LT; tr_tensor_layout_pow;
    TR_TENSOR_FLAT_UPG_UNZIP_LOCAL; tr_tensor_tpow; TR_TENSOR_TMUL_APPLY; TR_TENSOR_TPI_APPLY;
    COMPLEX_RING_PRODUCT; COMPLEX_RING_CLAUSES; CPRODUCT_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Reduction to wires: tr_tensor_flat_reso_done, tr_tensor_flat_reso_ready.  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_reso_done = new_definition
 `tr_tensor_flat_reso_done (A:(real^2)layout#(idx->complex)) (p:real) <=>
    tr_tensor_is_target (FST A) (SND A) p /\
    !rho. tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho
          ==> tr_tensor_flat_reso_price rho A = &2 rpow p`;;

let tr_tensor_flat_reso_ready = new_definition
 `tr_tensor_flat_reso_ready (A:(real^2)layout#(idx->complex)) (p:real)
                            (b:real) <=>
    !e. &0 < e
        ==> ?B q. tr_tensor_flat_reso_done B q /\
                  ?N. !n. N <= n
                          ==> tr_tensor_flat_reso_gives
                                (tr_tensor_flat_reso_pow A n)
                                (tr_tensor_flat_reso_pow B n)
                                ((q - p + e) * &n) (b * &n)`;;

let TR_TENSOR_FLAT_RESO_PRICE_MUL = prove
 (`!rho (A:(real^2)layout#(idx->complex)) B.
        tr_tensor_flat_profile rho /\
        tr_tensor_flat_reso A /\ tr_tensor_flat_reso B
        ==> tr_tensor_flat_reso_price rho (tr_tensor_flat_reso_mul A B) =
            tr_tensor_flat_reso_price rho A * tr_tensor_flat_reso_price rho B`,
  ASM_SMT_TAC[tr_tensor_flat_reso; tr_tensor_flat_reso_price; tr_tensor_flat_reso_mul;
    TR_TENSOR_FLAT_PROFILE_MUL]);;

let TR_TENSOR_FLAT_RESO_PRICE_POW = prove
 (`!rho (A:(real^2)layout#(idx->complex)) n.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_reso A
        ==> tr_tensor_flat_reso_price rho (tr_tensor_flat_reso_pow A n) =
            tr_tensor_flat_reso_price rho A pow n`,
  ASM_SMT_TAC[tr_tensor_flat_reso; tr_tensor_flat_reso_price; tr_tensor_flat_reso_pow;
    TR_TENSOR_FLAT_PROFILE_POW]);;

let TR_TENSOR_FLAT_RESO_DONE_RESO = prove
 (`!(A:(real^2)layout#(idx->complex)) p.
        tr_tensor_flat_reso_done A p ==> tr_tensor_flat_reso A`,
  ASM_SIMP_TAC[tr_tensor_flat_reso_done; tr_tensor_flat_reso; TR_TENSOR_IS_TARGET_NONEMPTY]);;

let TR_TENSOR_FLAT_RESO_DONE_MUL = prove
 (`!(A:(real^2)layout#(idx->complex)) B p q.
        tr_tensor_flat_reso_done A p /\ tr_tensor_flat_reso_done B q
        ==> tr_tensor_flat_reso_done (tr_tensor_flat_reso_mul A B) (p + q)`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_DONE_RESO; tr_tensor_flat_reso_done; tr_tensor_flat_reso_mul;
    TR_TENSOR_IS_TARGET_RULES; TR_TENSOR_FLAT_RESO_PRICE_MUL; RPOW_ADD]);;

let TR_TENSOR_FLAT_RESO_READY_MONO = prove
 (`!(A:(real^2)layout#(idx->complex)) p q b c.
        tr_tensor_flat_reso_ready A p b /\ q <= p /\ b <= c
        ==> tr_tensor_flat_reso_ready A q c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_reso_ready] THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_GIVES_MONO; REAL_LE_RMUL]);;

let TR_TENSOR_FLAT_RESO_READY_CLOSED = prove
 (`!(A:(real^2)layout#(idx->complex)) p b.
        (!e. &0 < e ==> tr_tensor_flat_reso_ready A (p - e) b)
        ==> tr_tensor_flat_reso_ready A p b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_reso_ready] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `q - (p - e / &2) + e / &2 = q - p + e`]);;

let TR_TENSOR_FLAT_RESO_READY_OF_DONE = prove
 (`!(A:(real^2)layout#(idx->complex)) B p.
        tr_tensor_flat_reso_gives A B (&0) (&0) /\ tr_tensor_flat_reso_done B p
        ==> tr_tensor_flat_reso_ready A p (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_flat_reso_ready] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`B:(real^2)layout#(idx->complex)`; `p:real`] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_GIVES_MONO;
    TR_TENSOR_FLAT_RESO_GIVES_POW0; REAL_LE_MUL]);;

let TR_TENSOR_FLAT_RESO_READY_STEP = prove
 (`!(A:(real^2)layout#(idx->complex)) B C p q r b c.
        tr_tensor_flat_reso_done C r /\
        (!e. &0 < e
             ==> ?N. !n. N <= n
                         ==> tr_tensor_flat_reso_gives
                               (tr_tensor_flat_reso_pow A n)
                               (tr_tensor_flat_reso_mul
                                  (tr_tensor_flat_reso_pow B n)
                                  (tr_tensor_flat_reso_pow C n))
                               ((q - p + r + e) * &n) (b * &n)) /\
        tr_tensor_flat_reso_ready B q c
        ==> tr_tensor_flat_reso_ready A p (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_reso_ready] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(real^2)layout#(idx->complex)`
    (X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `N1:num`)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_flat_reso_mul (D:(real^2)layout#(idx->complex)) C`;
                        `d + r:real`] THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_RESO_DONE_MUL] THEN
  EXISTS_TAC `MAX N1 N2` THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_RESO_GIVES_MONO THEN
  MAP_EVERY EXISTS_TAC [`(q - p + r + e / &2) * &n + (d - q + e / &2) * &n`;
                        `b * &n + c * &n`] THEN
  CONJ_TAC THENL
   [ALL_TAC; CONJ_TAC THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_RESO_GIVES_POST THEN
  EXISTS_TAC `tr_tensor_flat_reso_mul (tr_tensor_flat_reso_pow D n)
                                      (tr_tensor_flat_reso_pow C n)` THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_GIVES_FOLD_MUL; TR_TENSOR_FLAT_RESO_GIVES_TRANS;
    TR_TENSOR_FLAT_RESO_GIVES_CARRY]);;

let TR_TENSOR_FLAT_RESO_LOG_LE = prove
 (`!rho (A:(real^2)layout#(idx->complex)) B r b x y n.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_good rho /\
        tr_tensor_flat_reso A /\ tr_tensor_flat_reso B /\ 0 < n /\
        tr_tensor_flat_reso_gives A B (r * &n) b /\
        tr_tensor_flat_reso_price rho A = &2 rpow (x * &n) /\
        tr_tensor_flat_reso_price rho B = &2 rpow (y * &n)
        ==> y <= x + r`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_GIVES_PRICE_LE; RPOW_ADD; RPOW_MONO_LE_EQ; REAL_ADD_RDISTRIB;
    REAL_LE_RMUL_EQ]);;

let TR_TENSOR_FLAT_RESO_PRICE_POW_EQ = prove
 (`!rho (A:(real^2)layout#(idx->complex)) p n.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_reso A /\
        tr_tensor_flat_reso_price rho A = &2 rpow p
        ==> tr_tensor_flat_reso_price rho (tr_tensor_flat_reso_pow A n) =
            &2 rpow (p * &n)`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_PRICE_POW; RPOW_POW; RPOW_RPOW]);;

let TR_TENSOR_FLAT_RESO_READY_LOWER = prove
 (`!rho (A:(real^2)layout#(idx->complex)) p b q.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho /\
        tr_tensor_flat_reso A /\ tr_tensor_flat_reso_ready A p b /\
        tr_tensor_flat_reso_price rho A = &2 rpow q
        ==> p <= q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!e. &0 < e ==> p <= q + e` MP_TAC THENL
   [ALL_TAC;
    MESON_TAC[REAL_ARITH `q < p ==> &0 < (p - q) / &2 /\ ~(p <= q + (p - q) / &2)`;
              REAL_NOT_LT]] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o REWRITE_RULE[tr_tensor_flat_reso_ready]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(real^2)layout#(idx->complex)`
    (X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`))))) THEN
  REWRITE_TAC[ARITH_RULE `N <= N + 1`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`;
                 `tr_tensor_flat_reso_pow (A:(real^2)layout#(idx->complex)) (N + 1)`;
                 `tr_tensor_flat_reso_pow (B:(real^2)layout#(idx->complex)) (N + 1)`;
                 `r - p + e:real`; `b * &(N + 1)`; `q:real`; `r:real`; `N + 1`]
    TR_TENSOR_FLAT_RESO_LOG_LE) THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_TIGHT_GOOD; TR_TENSOR_FLAT_RESO_PRICE_POW_EQ;
    tr_tensor_flat_reso_done; tr_tensor_flat_reso; tr_tensor_flat_reso_pow;
      TR_TENSOR_FLAT_PROFILE_POW_FMT_NE; TR_TENSOR_FLAT_RESO_DONE_RESO]);;

(* ------------------------------------------------------------------------- *)
(* Caps: shared labels and edges.                                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_cap_label = new_definition
 `tr_tensor_flat_cap_label (s:real^2->bool) (Iz:idx->bool) =
    (tr_tensor_flat_sh s Iz, tr_tensor_shared complex_ring s)`;;

let tr_tensor_flat_cap_edge = new_definition
 `tr_tensor_flat_cap_edge (a:real^2) (b:real^2) (Iz:idx->bool) =
    (tr_tensor_layout_wire a b Iz, tr_tensor_wire complex_ring)`;;

let TR_TENSOR_FLAT_CAP_LABEL_RESO = prove
 (`!(s:real^2->bool) Iz.
        FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_reso (tr_tensor_flat_cap_label s Iz)`,
  SIMP_TAC[tr_tensor_flat_reso; tr_tensor_flat_cap_label; TR_TENSOR_FLAT_PROFILE_SH_FMT_NE]);;

let TR_TENSOR_FLAT_CAP_EDGE_RESO = prove
 (`!(a:real^2) b Iz.
        FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_reso (tr_tensor_flat_cap_edge a b Iz)`,
  SIMP_TAC[tr_tensor_flat_reso; tr_tensor_flat_cap_edge; TR_TENSOR_LAYOUT_REL_WIRE;
    TR_BASIC_IXPROD_EQ_EMPTY]);;

let TR_TENSOR_FLAT_CAP_EDGE_DONE = prove
 (`!(a:real^2) b Iz.
        FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_reso_done (tr_tensor_flat_cap_edge a b Iz)
              (dist(a,b) * tr_tensor_bits Iz)`,
  ASM_SMT_TAC[tr_tensor_flat_reso_done; tr_tensor_flat_cap_edge; tr_tensor_flat_reso_price;
    TR_TENSOR_IS_TARGET_RULES; TR_TENSOR_FLAT_PROFILE_WIRE_EQ; tr_tensor_flat_profile_tight]);;

let TR_TENSOR_FLAT_UPG_SH_REL = prove
 (`!(s:real^2->bool) X.
     FINITE s /\ FINITE X
     ==> tr_tensor_layout_fmt (tr_tensor_flat_sh s X) = ixpi s (\i. X) /\
         !t x y. tr_tensor_layout_rel (tr_tensor_flat_sh s X) t x y <=>
                 x IN ixpi s (\i. X) /\ y IN ixpi s (\i. X) /\
                 (t IN s ==> ixapp s x t = ixapp s y t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_flat_sh; tr_tensor_layout_shared; TR_TENSOR_LAYOUT_REL_PI;
               TR_TENSOR_LAYOUT_REL_ATOM] THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_IXAPP_CONST]);;

let TR_TENSOR_FLAT_CAP_LABEL_FOLD = prove
 (`!(s:real^2->bool) Iz n.
        FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_reso_gives (tr_tensor_flat_cap_label s (ixpow Iz n))
              (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_label s Iz) n)
              (&0) (&0) /\
            tr_tensor_flat_reso_gives
              (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_label s Iz) n)
              (tr_tensor_flat_cap_label s (ixpow Iz n)) (&0) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_RESO_GIVES_EQUIV THEN
  EXISTS_TAC `\x. ixfun (s:real^2->bool)
                    (\i. ixfun {j:num | j < n}
                           (\j. ixapp s (ixapp {j:num | j < n} x j) i))` THEN
  REWRITE_TAC[tr_tensor_flat_cap_label; tr_tensor_flat_reso_pow] THEN
  SUBGOAL_THEN `FINITE (ixpow Iz n) /\ FINITE {j:num | j < n}` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_flat_sh; TR_TENSOR_LAYOUT_REL_SHARED;
               TR_TENSOR_LAYOUT_REL_POW; tr_tensor_layout_local;
               TR_TENSOR_FLAT_PROFILE_ID_UNWIND] THEN
  REPEAT CONJ_TAC THENL
   [TR_IX_BIJ_TAC
     `\y. ixfun {j:num | j < n}
            (\j. ixfun (s:real^2->bool) (\i. ixapp {j:num | j < n} (ixapp s y i) j))`;
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW;
      TR_BASIC_IXFUN_EQ; IN_ELIM_THM; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TENSORS_COMPLEX] THEN
    SIMP_TAC[FINITE_NUMSEG_LT; TR_TENSOR_FLAT_PROFILE_CPRODUCT_IND] THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ]]);;

let TR_TENSOR_FLAT_UPG_WIRE_REL = prove
 (`!(a:S) b X.
     FINITE X
     ==> tr_tensor_layout_fmt (tr_tensor_layout_wire a b X) = ixprod X X /\
         !u p q. tr_tensor_layout_rel (tr_tensor_layout_wire a b X) u p q <=>
                 p IN ixprod X X /\ q IN ixprod X X /\
                 (u = a ==> ixfst p = ixfst q) /\ (u = b ==> ixsnd p = ixsnd q)`,
  ASM_SMT_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_BASIC_IXPROD_FST_SND]);;

let TR_TENSOR_FLAT_CAP_EDGE_FOLD = prove
 (`!(a:real^2) b Iz n.
        FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_reso_gives (tr_tensor_flat_cap_edge a b (ixpow Iz n))
              (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_edge a b Iz) n)
              (&0) (&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_tensor_flat_reso_pow (tr_tensor_flat_cap_edge (a:real^2) b Iz) n`;
    `tr_tensor_flat_cap_edge (a:real^2) b (ixpow Iz n)`;
    `\u. ixpair (ixfun {i:num | i < n} (\i. ixfst (ixapp {i:num | i < n} u i)))
                (ixfun {i:num | i < n} (\i. ixsnd (ixapp {i:num | i < n} u i)))`]
    TR_TENSOR_FLAT_RESO_GIVES_EQUIV) THEN
  REWRITE_TAC[tr_tensor_flat_reso_pow; tr_tensor_flat_cap_edge] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_UPG_WIRE_REL; TR_TENSOR_LAYOUT_REL_POW;
    TR_TENSOR_FLAT_PROFILE_IXPOW_NE] THEN
  MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. (Iz:idx->bool)`;
                 `\i:num. (Iz:idx->bool)`] TR_TENSOR_FLAT_UPG_UNZIP_BIJ) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT1 o REWRITE_RULE[BIJ; INJ]) THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_FLAT_UPG_WIRE_REL; TR_TENSOR_LAYOUT_REL_POW;
    TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_TENSOR_TPOW_APPLY;
    tr_tensor_wire; COMPLEX_RING_PRODUCT; COMPLEX_RING_CLAUSES;
    TR_TENSOR_FLAT_PROFILE_CPRODUCT_IND; TR_TENSOR_FLAT_PROFILE_IXPOW_NE]);;

let TR_TENSOR_FLAT_CAP_GRAFT = prove
 (`!(A:(real^2)layout#(idx->complex)) B (Iz:C->bool) p d g m.
        FINITE Iz /\ ~(Iz = {}) /\
        tr_tensor_layout_local (FST B) (FST A) d /\
        (!y. y IN tr_tensor_layout_fmt (FST B) ==> g y IN Iz) /\
        (!y z. y IN tr_tensor_layout_fmt (FST B) /\
               z IN tr_tensor_layout_fmt (FST B) /\ d y = d z /\ g y = g z
               ==> y = z) /\
        tr_tensor_tp dist (FST B)
          (\y. if m y then Cx(&1) else Cx(&0)) p /\
        (!y. y IN tr_tensor_layout_fmt (FST B)
             ==> SND A (d y) * (if m y then Cx(&1) else Cx(&0)) = SND B y)
        ==> tr_tensor_flat_reso_gives A B p (tr_tensor_bits Iz)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`LA:(real^2)layout`; `TA:idx->complex`;
                       `LB:(real^2)layout`; `TB:idx->complex`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_flat_reso_gives; tr_tensor_flat_reso_relay] THEN
  EXISTS_TAC `\z. (if (d:idx->idx) (ixsnd z) = ixfst z then Cx(&1) else Cx(&0)) *
                  (if (m:idx->bool) (ixsnd z) then Cx(&1) else Cx(&0))` THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_UPG_INTS_MUL; TR_TENSOR_FLAT_UPG_COND_INTS];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_ADD_LID] THEN MATCH_MP_TAC TR_TENSOR_TP_MUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_TP THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ_CX THEN
      EXISTS_TAC `LA:(real^2)layout` THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_FST;
        TR_TENSOR_LAYOUT_LOCAL_COMP; TR_TENSOR_LAYOUT_LOCAL_SND];
      ASM_SMT_TAC[TR_TENSOR_TP_PULL_CONGR; TR_TENSOR_LAYOUT_LOCAL_SND]];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_RPOW_BITS] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (tr_tensor_layout_fmt (LB:(real^2)layout))
        (\y. if (d:idx->idx) y = x then &1 else &0)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_LE; TR_TENSOR_LAYOUT_FINITE; COMPLEX_NORM_MUL; COMPLEX_NORM_CX];
      ALL_TAC] THEN
    SIMP_TAC[GSYM SUM_RESTRICT_SET; SUM_CONST; FINITE_RESTRICT; TR_TENSOR_LAYOUT_FINITE;
      REAL_MUL_RID; REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS
     `CARD (IMAGE (g:idx->C)
              {y | y IN tr_tensor_layout_fmt (LB:(real^2)layout) /\ (d:idx->idx) y = x})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
      SIMP_TAC[FINITE_RESTRICT; TR_TENSOR_LAYOUT_FINITE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[CARD_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (tr_tensor_layout_fmt (LA:(real^2)layout))
        (\x. if x = (d:idx->idx) y
             then (TA:idx->complex) (d y) *
                  (if (m:idx->bool) y then Cx(&1) else Cx(&0))
             else vec 0)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_MUL_LID];
      ASM_SMT_TAC[VSUM_DELTA; TR_TENSOR_LAYOUT_LOCAL_IN]]]);;

let TR_TENSOR_FLAT_CAP_INSERT_GIVES = prove
 (`!(s:real^2->bool) a b c (Iz:idx->bool) p test.
        FINITE s /\ a IN s /\ b IN s /\ FINITE Iz /\ ~(Iz = {}) /\
        tr_tensor_flat_cap_mask a b c Iz p test
        ==> tr_tensor_flat_reso_gives (tr_tensor_flat_cap_label s Iz)
              (tr_tensor_flat_reso_mul (tr_tensor_flat_cap_label (c INSERT s) Iz)
                                       (tr_tensor_flat_cap_edge a b Iz))
              p (&3 * tr_tensor_bits Iz)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "diag" o CONJUNCT1 o REWRITE_RULE[tr_tensor_flat_cap_mask]) THEN
  SUBGOAL_THEN `&3 * tr_tensor_bits (Iz:idx->bool) =
                tr_tensor_bits (ixprod Iz (ixprod Iz Iz))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_BITS_PROD; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_CAP_GRAFT THEN
  MAP_EVERY EXISTS_TAC
   [`\z. ixfun (s:real^2->bool) (\q. ixapp (c INSERT s) (ixfst z) q)`;
    `\z. ixpair (ixapp (c INSERT (s:real^2->bool)) (ixfst z) c) (ixsnd z)`;
    `\z. (test:idx->idx->idx->idx->idx->bool)
           (ixapp (c INSERT (s:real^2->bool)) (ixfst z) a) (ixfst (ixsnd z))
           (ixapp (c INSERT s) (ixfst z) b) (ixsnd (ixsnd z))
           (ixapp (c INSERT s) (ixfst z) c)`] THEN
  REWRITE_TAC[tr_tensor_flat_cap_label; tr_tensor_flat_cap_edge; tr_tensor_flat_reso_mul] THEN
  SUBGOAL_THEN `FINITE (c INSERT (s:real^2->bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY; TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_FLAT_UPG_SH_REL; TR_TENSOR_FLAT_UPG_WIRE_REL;
               TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_FLAT_UPG_SH_REL;
     TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
     TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    MAP_EVERY X_GEN_TAC [`y:idx`; `z:idx`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ixfst y = ixfst (z:idx)` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPEC `c INSERT (s:real^2->bool)` TR_BASIC_IXPI_EXT) THEN
      MAP_EVERY EXISTS_TAC [`\i:real^2. (Iz:idx->bool)`; `\i:real^2. (Iz:idx->bool)`] THEN
      ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXFUN_EQ];
      ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]];
    FIRST_X_ASSUM(MP_TAC o ISPECL
     [`tr_tensor_layout_prod (tr_tensor_flat_sh (c INSERT (s:real^2->bool)) Iz)
                             (tr_tensor_layout_wire (a:real^2) b Iz)`;
      `\y. ixapp (c INSERT (s:real^2->bool)) (ixfst y) a`; `\y. ixfst (ixsnd y)`;
      `\y. ixapp (c INSERT (s:real^2->bool)) (ixfst y) b`; `\y. ixsnd (ixsnd y)`;
      `\y. ixapp (c INSERT (s:real^2->bool)) (ixfst y) c`] o
      CONJUNCT2 o REWRITE_RULE[tr_tensor_flat_cap_mask]) THEN
    ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_FLAT_UPG_SH_REL;
      TR_TENSOR_FLAT_UPG_WIRE_REL; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST;
      TR_BASIC_IXPROD_FST_SND];
    MAP_EVERY X_GEN_TAC [`x:idx`; `y:idx`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; CONJUNCT2 TR_TENSOR_SHARED_APPLY; tr_tensor_wire;
                 COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[CONJUNCT1 TR_TENSOR_SHARED_APPLY; COMPLEX_RING_CLAUSES;
                TR_TENSOR_FLAT_CAP_INDICATOR_MUL_LEMMA] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ixapp (c INSERT (s:real^2->bool)) x a IN Iz /\
      ixapp (c INSERT s) x b IN Iz /\ ixapp (c INSERT s) x c IN Iz /\
      ixfst y IN Iz /\ ixsnd y IN Iz`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_IXAPP_CONST; TR_BASIC_IXPROD_FST_SND];
      ALL_TAC] THEN
    EQ_TAC THEN STRIP_TAC THENL
     [ASM_SMT_TAC[];
      CONJ_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
      SUBGOAL_THEN `ixapp (c INSERT (s:real^2->bool)) x b = ixapp (c INSERT s) x a /\
                    ixapp (c INSERT (s:real^2->bool)) x c = ixapp (c INSERT s) x a`
        (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
      ASM_SMT_TAC[]]]);;

let TR_TENSOR_FLAT_CAP_STEP_RELAY = prove
 (`!(s:real^2->bool) t a b c (Iz:idx->bool) e.
        tr_tensor_flat_cap_step s t a b c /\ FINITE Iz /\ ~(Iz = {}) /\ &0 < e
        ==> ?N. !n. N <= n
                    ==> tr_tensor_flat_reso_gives
                          (tr_tensor_flat_reso_pow
                             (tr_tensor_flat_cap_label s Iz) n)
                          (tr_tensor_flat_reso_mul
                             (tr_tensor_flat_reso_pow
                                (tr_tensor_flat_cap_label t Iz) n)
                             (tr_tensor_flat_reso_pow
                                (tr_tensor_flat_cap_edge a b Iz) n))
                          ((tr_tensor_perim3 dist a b c * tr_tensor_bits Iz +
                            e) * &n)
                          (&3 * tr_tensor_bits Iz * &n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_cap_step] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:real^2`; `b:real^2`; `c:real^2`; `Iz:idx->bool`; `e:real`]
    TR_TENSOR_FLAT_CAP_EVENTUALLY_MASK) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `test:idx->idx->idx->idx->idx->bool` o
    C MATCH_MP (ASSUME `N:num <= n`)) THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `a:real^2`; `b:real^2`; `c:real^2`;
                 `ixpow Iz n`;
                 `(tr_tensor_perim3 dist (a:real^2) b c * tr_tensor_bits (Iz:idx->bool) + e) * &n`;
                 `test:idx->idx->idx->idx->idx->bool`]
    TR_TENSOR_FLAT_CAP_INSERT_GIVES) THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_IXPOW_NE] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_CAP_LABEL_FOLD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t:real^2->bool`; `Iz:idx->bool`; `n:num`]
    TR_TENSOR_FLAT_CAP_LABEL_FOLD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_CAP_EDGE_FOLD) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_RESO_GIVES_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`(tr_tensor_perim3 dist (a:real^2) b c * tr_tensor_bits (Iz:idx->bool) + e) * &n`;
    `&3 * tr_tensor_bits (ixpow (Iz:idx->bool) n)`] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_LE_REFL; TR_TENSOR_BITS_FUN] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_RESO_GIVES_POST THEN
  EXISTS_TAC `tr_tensor_flat_reso_mul
                (tr_tensor_flat_cap_label (c INSERT (s:real^2->bool)) (ixpow Iz n))
                (tr_tensor_flat_cap_edge (a:real^2) b (ixpow Iz n))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_FLAT_RESO_GIVES_PRE];
    MP_TAC(ISPECL
     [`tr_tensor_flat_cap_label (c INSERT (s:real^2->bool)) (ixpow Iz n)`;
      `tr_tensor_flat_reso_pow (tr_tensor_flat_cap_label (t:real^2->bool) Iz) n`;
      `tr_tensor_flat_cap_edge (a:real^2) b (ixpow Iz n)`;
      `tr_tensor_flat_reso_pow (tr_tensor_flat_cap_edge (a:real^2) b Iz) n`;
      `&0`; `&0`; `&0`; `&0`] TR_TENSOR_FLAT_RESO_GIVES_MUL) THEN
    ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_GIVES_PRE; TR_TENSOR_FLAT_RESO_GIVES_PUSH;
      tr_tensor_flat_cap_label; TR_TENSOR_FLAT_PUSH_SH_DROP; FINITE_INSERT; FINITE_SUBSET;
        TR_TENSOR_FLAT_PROFILE_IXPOW_NE]]);;

let TR_TENSOR_FLAT_CAP_CHAIN_READY = prove
 (`!(s:real^2->bool) t k (Iz:idx->bool) d r.
        tr_tensor_flat_cap_chain s t k /\ FINITE Iz /\ ~(Iz = {}) /\
        tr_tensor_flat_reso_ready (tr_tensor_flat_cap_label t Iz)
          (tr_tensor_flat_width t * tr_tensor_bits Iz - d) r
        ==> tr_tensor_flat_reso_ready (tr_tensor_flat_cap_label s Iz)
              (tr_tensor_flat_width s * tr_tensor_bits Iz - d)
              (&3 * tr_tensor_bits Iz * &k + r)`,
  ONCE_REWRITE_TAC[IMP_CONJ] THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_CAP_CHAIN_INDUCT THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_READY_MONO; REAL_LE_MUL; TR_TENSOR_BITS_NONNEG];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Iz:idx->bool`; `d:real`; `r:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_RESO_READY_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_flat_width s * tr_tensor_bits (Iz:idx->bool) - d`;
    `&3 * tr_tensor_bits (Iz:idx->bool) + (&3 * tr_tensor_bits Iz * &n + r)`] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_LE_REFL; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_RESO_READY_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_flat_cap_label (t:real^2->bool) Iz`;
    `tr_tensor_flat_cap_edge (a:real^2) b Iz`;
    `tr_tensor_flat_width t * tr_tensor_bits (Iz:idx->bool) - d`;
    `dist(a:real^2,b) * tr_tensor_bits (Iz:idx->bool)`] THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_EDGE_DONE] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_CAP_STEP_RELAY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_RESO_GIVES_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`(tr_tensor_perim3 dist (a:real^2) b c * tr_tensor_bits (Iz:idx->bool) + e) * &m`;
    `&3 * tr_tensor_bits (Iz:idx->bool) * &m`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `tr_tensor_flat_cap_step (s:real^2->bool) t a b c` THEN
  REWRITE_TAC[tr_tensor_flat_cap_step] THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING);;

let TR_TENSOR_FLAT_UPG_CARD_INSERT_LE = prove
 (`!(x:A) s. FINITE s ==> CARD (x INSERT s) <= CARD s + 1`,
  SIMP_TAC[CARD_CLAUSES] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;

let TR_TENSOR_FLAT_CAP_READY = prove
 (`!(s:real^2->bool) (Iz:idx->bool).
        FINITE s /\ ~(s = {}) /\ FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_reso_ready (tr_tensor_flat_cap_label s Iz)
              (tr_tensor_flat_width s * tr_tensor_bits Iz)
              (&10 * &(CARD s) * tr_tensor_bits Iz)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_FLAT_RESO_READY_CLOSED THEN
  X_GEN_TAC `delta:real` THEN DISCH_TAC THEN
  ABBREV_TAC `B = tr_tensor_bits (Iz:idx->bool)` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[TR_TENSOR_BITS_NONNEG]; ALL_TAC] THEN
  ABBREV_TAC `e = delta / (&1 + B)` THEN
  SUBGOAL_THEN `&0 < e /\ e * (&1 + B) = delta` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_RMUL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_CAP_FAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `z:real^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_CAP_CHAIN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_LE]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`z INSERT (s:real^2->bool)`; `--z:real^2`] TR_TENSOR_FLAT_CAP_CHAIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; FORALL_IN_INSERT; NORM_NEG] THEN
    ASM_MESON_TAC[REAL_LT_IMP_LE; REAL_LE_REFL];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_flat_reso_ready
      (tr_tensor_flat_cap_label (--z INSERT z INSERT (s:real^2->bool)) Iz)
      (tr_tensor_flat_width (--z INSERT z INSERT s) * B - delta) (&0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_FLAT_RESO_READY_MONO THEN
    MAP_EVERY EXISTS_TAC [`dist(--z:real^2,z) * B`; `&0`] THEN
    REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_FLAT_RESO_READY_OF_DONE THEN
      ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_EDGE_DONE; TR_TENSOR_FLAT_RESO_GIVES_PUSH;
        tr_tensor_flat_cap_label; tr_tensor_flat_cap_edge; TR_TENSOR_FLAT_PUSH_SH_WIRE;
        FINITE_INSERT];
      SUBGOAL_THEN
       `tr_tensor_flat_width (--z INSERT z INSERT (s:real^2->bool)) * B <=
        (dist(--z,z) + e) * B` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `z INSERT (s:real^2->bool)`;
                 `CARD(s:real^2->bool)`; `Iz:idx->bool`; `delta:real`;
                 `&3 * tr_tensor_bits (Iz:idx->bool) * &(CARD(z INSERT (s:real^2->bool))) + &0`]
    TR_TENSOR_FLAT_CAP_CHAIN_READY) THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_CHAIN_READY] THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_RESO_READY_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_flat_width (s:real^2->bool) * B - delta`;
    `&3 * B * &(CARD(s:real^2->bool)) +
     (&3 * B * &(CARD(z INSERT (s:real^2->bool))) + &0)`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  SUBGOAL_THEN `&(CARD(z INSERT (s:real^2->bool))) <= &(CARD s) + &1 /\
                &1 <= &(CARD(s:real^2->bool))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_UPG_CARD_INSERT_LE; CARD_EQ_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Tight prices.                                                             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_FLAT_CAP_BOOL_PRICE = prove
 (`!rho (s:real^2->bool).
        tr_tensor_flat_profile rho /\ FINITE s
        ==> tr_tensor_flat_reso_price rho
              (tr_tensor_flat_cap_label s (ixnums 2)) =
            &2 rpow (tr_tensor_flat_profile_overhead rho s)`,
  ASM_SMT_TAC[tr_tensor_flat_reso_price; tr_tensor_flat_cap_label; tr_tensor_flat_profile_overhead;
    tr_tensor_flat_profile_sh_price;
    TR_TENSOR_FLAT_PROFILE_RPOW_LOG; TR_TENSOR_FLAT_PROFILE_SHARED_NE;
    TR_TENSOR_FLAT_UPG_IXNUMS2]);;

let TR_TENSOR_FLAT_UPG_LABEL_POW_RESO = prove
 (`!(s:real^2->bool) Iz n.
        FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_reso (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_label s Iz) n)`,
  SIMP_TAC[tr_tensor_flat_reso; tr_tensor_flat_reso_pow; tr_tensor_flat_cap_label;
    TR_TENSOR_FLAT_PROFILE_POW_FMT_NE; TR_TENSOR_FLAT_PROFILE_SH_FMT_NE]);;

let TR_TENSOR_FLAT_UPG_EDGE_POW_RESO = prove
 (`!(a:real^2) b Iz n.
        FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_reso (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_edge a b Iz) n)`,
  ASM_SMT_TAC[tr_tensor_flat_reso; tr_tensor_flat_reso_pow; TR_TENSOR_FLAT_PROFILE_POW_FMT_NE;
    TR_TENSOR_FLAT_CAP_EDGE_RESO]);;

let TR_TENSOR_FLAT_CAP_STEP_UPPER = prove
 (`!rho (s:real^2->bool) t a b c.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho /\
        tr_tensor_flat_cap_step s t a b c
        ==> tr_tensor_flat_profile_overhead rho t - tr_tensor_flat_width t <=
            tr_tensor_flat_profile_overhead rho s - tr_tensor_flat_width s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> tr_tensor_flat_profile_overhead rho t - tr_tensor_flat_width t <=
            (tr_tensor_flat_profile_overhead rho s - tr_tensor_flat_width s) + e`
  MP_TAC THENL
   [ALL_TAC;
    MESON_TAC[REAL_ARITH `q < p ==> &0 < (p - q) / &2 /\ ~(p <= q + (p - q) / &2)`;
              REAL_NOT_LT]] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `t:real^2->bool`; `a:real^2`; `b:real^2`;
                 `c:real^2`; `ixnums 2`; `e:real`] TR_TENSOR_FLAT_CAP_STEP_RELAY) THEN
  ASM_REWRITE_TAC[TR_TENSOR_FLAT_UPG_IXNUMS2] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[LE_ADD; TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2; REAL_MUL_RID] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `tr_tensor_flat_cap_step (s:real^2->bool) t a b c` THEN
  REWRITE_TAC[tr_tensor_flat_cap_step] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (t:real^2->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rho:(real^2)layout->(idx->complex)->real`;
    `tr_tensor_flat_reso_pow (tr_tensor_flat_cap_label (s:real^2->bool) (ixnums 2)) (N + 1)`;
    `tr_tensor_flat_reso_mul
       (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_label (t:real^2->bool) (ixnums 2)) (N + 1))
       (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_edge (a:real^2) b (ixnums 2)) (N + 1))`;
    `tr_tensor_perim3 dist (a:real^2) b c + e`; `&3 * &1 * &(N + 1)`;
    `tr_tensor_flat_profile_overhead rho (s:real^2->bool)`;
    `tr_tensor_flat_profile_overhead rho (t:real^2->bool) + dist(a:real^2,b)`;
    `N + 1`] TR_TENSOR_FLAT_RESO_LOG_LE) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_TIGHT_GOOD; ARITH_RULE `0 < N + 1`;
               TR_TENSOR_FLAT_UPG_LABEL_POW_RESO; TR_TENSOR_FLAT_UPG_IXNUMS2] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_flat_reso; tr_tensor_flat_reso_mul; TR_TENSOR_LAYOUT_REL_PROD;
     TR_BASIC_IXPROD_EQ_EMPTY] THEN
    ASM_SMT_TAC[TR_TENSOR_FLAT_UPG_LABEL_POW_RESO; TR_TENSOR_FLAT_UPG_EDGE_POW_RESO;
      TR_TENSOR_FLAT_UPG_IXNUMS2; tr_tensor_flat_reso];
    ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_PRICE_POW_EQ; TR_TENSOR_FLAT_CAP_LABEL_RESO;
      TR_TENSOR_FLAT_UPG_IXNUMS2; TR_TENSOR_FLAT_CAP_BOOL_PRICE];
    ASM_SIMP_TAC[TR_TENSOR_FLAT_RESO_PRICE_MUL; TR_TENSOR_FLAT_UPG_LABEL_POW_RESO;
                 TR_TENSOR_FLAT_UPG_EDGE_POW_RESO; TR_TENSOR_FLAT_UPG_IXNUMS2] THEN
    SUBGOAL_THEN
     `tr_tensor_flat_reso_price rho
        (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_label (t:real^2->bool) (ixnums 2))
                                 (N + 1)) =
      &2 rpow (tr_tensor_flat_profile_overhead rho t * &(N + 1)) /\
      tr_tensor_flat_reso_price rho
        (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_edge (a:real^2) b (ixnums 2))
                                 (N + 1)) =
      &2 rpow (dist(a,b) * &(N + 1))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_PRICE_POW_EQ; TR_TENSOR_FLAT_CAP_LABEL_RESO;
       TR_TENSOR_FLAT_CAP_EDGE_RESO; TR_TENSOR_FLAT_UPG_IXNUMS2; TR_TENSOR_FLAT_CAP_BOOL_PRICE;
       TR_TENSOR_FLAT_CAP_EDGE_DONE; TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2; tr_tensor_flat_reso_done];
      SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `&0 < &2`; REAL_ADD_RDISTRIB]]]);;

let TR_TENSOR_FLAT_CAP_CHAIN_UPPER = prove
 (`!rho (s:real^2->bool) t k.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho /\
        tr_tensor_flat_cap_chain s t k
        ==> tr_tensor_flat_profile_overhead rho t - tr_tensor_flat_width t <=
            tr_tensor_flat_profile_overhead rho s - tr_tensor_flat_width s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`k:num`,`k:num`) THEN SPEC_TAC(`t:real^2->bool`,`t:real^2->bool`) THEN
  SPEC_TAC(`s:real^2->bool`,`s:real^2->bool`) THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_CAP_CHAIN_INDUCT THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_CAP_STEP_UPPER]);;

let TR_TENSOR_FLAT_PROFILE_TIGHT_OVERHEAD = prove
 (`!rho (s:real^2->bool).
        tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_tight rho /\
        FINITE s
        ==> tr_tensor_flat_profile_overhead rho s = tr_tensor_flat_width s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:real^2->bool = {}` THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_OVERHEAD_SUBSINGLETON; CARD_CLAUSES; tr_tensor_flat_width];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[TR_TENSOR_FLAT_RESO_READY_LOWER; TR_TENSOR_FLAT_CAP_LABEL_RESO;
      TR_TENSOR_FLAT_UPG_IXNUMS2; TR_TENSOR_FLAT_CAP_READY; TR_TENSOR_FLAT_CAP_BOOL_PRICE;
      TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2; REAL_MUL_RID]] THEN
  SUBGOAL_THEN
   `!n (s:real^2->bool).
        FINITE s /\ ~(s = {}) /\ CARD s = n
        ==> tr_tensor_flat_profile_overhead rho s <= tr_tensor_flat_width s`
  (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `u:real^2->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`norm:real^2->real`; `u:real^2->bool`]
    TR_TENSOR_FLAT_PROFILE_FINITE_ARGMAX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `z:real^2` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `u DELETE (z:real^2) = {}` THENL
   [SUBGOAL_THEN `u = {z:real^2}` SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_OVERHEAD_SUBSINGLETON; FINITE_SING; CARD_SING;
                 LE_REFL] THEN
    MP_TAC(ISPECL [`z:real^2`; `z:real^2`] TR_TENSOR_FLAT_CAP_WIDTH_PAIR) THEN
    REWRITE_TAC[SET_RULE `{a:real^2,a} = {a}`; DIST_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u DELETE (z:real^2)`; `z:real^2`] TR_TENSOR_FLAT_CAP_CHAIN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN `z INSERT (u DELETE (z:real^2)) = u` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `u DELETE (z:real^2)`;
                 `u:real^2->bool`; `CARD(u DELETE (z:real^2))`]
    TR_TENSOR_FLAT_CAP_CHAIN_UPPER) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `CARD(u DELETE (z:real^2))`) THEN
  ASM_SMT_TAC[CARD_DELETE; CARD_EQ_0; FINITE_DELETE]);;
