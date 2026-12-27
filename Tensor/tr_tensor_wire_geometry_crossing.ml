(* ========================================================================= *)
(* The wire laws from log prices                                             *)
(* (TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP). The shifted       *)
(* fermionic decomposition of a pair of wires                                *)
(* (Tensor/tr_shared_spectral_books_extraction.ml and                        *)
(* Tensor/tr_shared_spectral_books_energy.ml) gives the crossing law         *)
(* (TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CROSSING); a charge calculus (compare  *)
(* tr_tensor_tp of Tensor/tr_tensor_price.ml) gives the pseudometric laws of *)
(* the wire distance; splitting a moving leg with an unbalanced crossing     *)
(* gives convexity of two-leg placement costs along a segment                *)
(* (TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_SINGLE), and coupling two    *)
(* moves gives joint (Busemann) convexity                                    *)
(* (TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_JOINT).                      *)
(*                                                                           *)
(*   tr_tensor_wire_geometry_log_price_placed X Z L x y  the layout L with   *)
(*                                     two movable legs at x and y           *)
(*   tr_tensor_wire_geometry_log_price_landscape A val f  f is a landscape   *)
(*   tr_tensor_wire_geometry_log_price_cost d x y z w p p' t u v             *)
(*   TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP (the result)       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_wire_geometry_log_price.ml): a  *)
(* log price is the data (A,val,d,pen) on a site set A with                  *)
(* tr_tensor_wire_geometry_log_price A val d pen; layouts have support in A  *)
(* and sites are points of A.                                                *)
(* - tr_tensor_wire_geometry_log_price_placed: the formats X, Z of the two   *)
(*   legs are finite sets of idx (the format of the placed layout is         *)
(*   ixprod X (ixprod Z (tr_tensor_layout_fmt L)), nonempty when the tensor  *)
(*   is nonzero).                                                            *)
(* - tr_tensor_wire_geometry_log_price_landscape (an existential over X, Z,  *)
(*   the layout L, the nonzero tensor TT and the affine change k, b)         *)
(*   quantifies over finite sets X, Z of idx and layouts L with support in   *)
(*   A; it depends on the log price only through A and val. The affine       *)
(*   identity is stated for x, y IN A.                                       *)
(* - The result (no proposition names its statement) holds for every site    *)
(*   type S: on a finite nonempty site set A the wire distance d of a log    *)
(*   price satisfies tr_tensor_wire_geometry_wire_laws A d. No theorem has   *)
(*   it as a hypothesis: where a proof uses it, it cites this theorem.       *)
(* - The helpers: the constants tr_tensor_wire_geometry_log_price_charge     *)
(*   (with _nz for a nonzero tensor), _cost, _pull_to, _split_goal,          *)
(*   _insert_cut; cuts are written as explicit finite sums                   *)
(*   (TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CUT, _WORKS_TRANSFER, _SHIFTED,      *)
(*   _UNBALANCED); splitting, coupling, the swap and start and stop are      *)
(*   _SPLIT, _COUPLE, _LANDSCAPE_SWAP, _PULL_START_STOP; tensor powers use   *)
(*   ixpow formats (_POWER_LOCAL, _POWER_LANDSCAPE).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 75 of the 77 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_wire_geometry_log_price.ml";;
needs "Tensor/tr_tensor_price_basic.ml";;
needs "Tensor/tr_shared_spectral_books_extraction.ml";;
needs "Tensor/tr_shared_spectral_books_energy.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The pseudometric laws and the crossing law.                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wire_geometry_log_price_nz = new_definition
 `tr_tensor_wire_geometry_log_price_nz (L:(S)layout) (TT:idx->complex) <=>
    ?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))`;;

let tr_tensor_wire_geometry_log_price_charge = new_definition
 `tr_tensor_wire_geometry_log_price_charge
     (val:(S)layout->(idx->complex)->real) L TT p <=>
    tr_tensor_wire_geometry_log_price_nz L TT ==> val L TT <= p`;;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS = prove
 (`!(A:S->bool) val d pen.
        tr_tensor_wire_geometry_log_price A val d pen
        ==> (!L TT U. tr_tensor_layout_supp L SUBSET A /\
                      (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
                      ==> val L TT = val L U) /\
            &0 <= pen /\
            (!L TT M U.
                tr_tensor_layout_supp L SUBSET A /\
                tr_tensor_layout_supp M SUBSET A /\
                tr_tensor_wire_geometry_log_price_nz M U /\
                tr_tensor_layout_res complex_ring L TT M U
                ==> val M U <= val L TT) /\
            (!L M TT U.
                tr_tensor_layout_supp L SUBSET A /\
                tr_tensor_layout_supp M SUBSET A /\
                tr_tensor_wire_geometry_log_price_nz L TT /\
                tr_tensor_wire_geometry_log_price_nz M U
                ==> val (tr_tensor_layout_prod L M)
                        (tr_tensor_tmul complex_ring TT U) =
                    val L TT + val M U) /\
            (!L TT n.
                tr_tensor_layout_supp L SUBSET A /\
                tr_tensor_wire_geometry_log_price_nz L TT
                ==> val (tr_tensor_layout_pow L n)
                        (tr_tensor_tpow complex_ring TT n) = &n * val L TT) /\
            (!s t X.
                s IN A /\ t IN A /\ FINITE X /\ ~(X = {})
                ==> val (tr_tensor_layout_wire s t X)
                        (tr_tensor_wire complex_ring) =
                    d s t * tr_tensor_bits X) /\
            (!L TT U.
                tr_tensor_layout_supp L SUBSET A /\
                tr_tensor_wire_geometry_log_price_nz L TT /\
                tr_tensor_wire_geometry_log_price_nz L U /\
                tr_tensor_wire_geometry_log_price_nz L (\x. TT x + U x)
                ==> val L (\x. TT x + U x) <= max (val L TT) (val L U) + pen)`,
  REWRITE_TAC[tr_tensor_wire_geometry_log_price;
              tr_tensor_wire_geometry_log_price_nz]);;

(* The lemma th at the log price of the assumptions, then at the terms tms.  *)

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC tms th =
  FIRST_ASSUM(MP_TAC o ISPECL tms o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th));;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_CONGR = prove
 (`!(L:(S)layout) TT U.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
        ==> (tr_tensor_wire_geometry_log_price_nz L TT <=>
             tr_tensor_wire_geometry_log_price_nz L U)`,
  REWRITE_TAC[tr_tensor_wire_geometry_log_price_nz] THEN MESON_TAC[]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_BOUND = prove
 (`!(val:(S)layout->(idx->complex)->real) L TT.
        tr_tensor_wire_geometry_log_price_charge val L TT (val L TT)`,
  REWRITE_TAC[tr_tensor_wire_geometry_log_price_charge; REAL_LE_REFL]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_CONGR = prove
 (`!(A:S->bool) val d pen L TT U p.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\
        tr_tensor_wire_geometry_log_price_charge val L TT p /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
        ==> tr_tensor_wire_geometry_log_price_charge val L U p`,
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS; tr_tensor_wire_geometry_log_price_charge;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_CONGR]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_RES_NZ = prove
 (`!(L:(S)layout) TT M U.
        tr_tensor_layout_res complex_ring L TT M U /\
        tr_tensor_wire_geometry_log_price_nz M U
        ==> tr_tensor_wire_geometry_log_price_nz L TT`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_COMPLEX; tr_tensor_wire_geometry_log_price_nz;
    COMPLEX_MUL_LZERO; COMPLEX_VEC_0; VSUM_EQ_0]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_RES = prove
 (`!(A:S->bool) val d pen L TT M U p.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\ tr_tensor_layout_supp M SUBSET A /\
        tr_tensor_wire_geometry_log_price_charge val L TT p /\
        tr_tensor_layout_res complex_ring L TT M U
        ==> tr_tensor_wire_geometry_log_price_charge val M U p`,
  ASM_SMT_TAC[tr_tensor_wire_geometry_log_price_charge;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_RES_NZ]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_PULL = prove
 (`!(A:S->bool) val d pen L TT M f p.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\ tr_tensor_layout_supp M SUBSET A /\
        tr_tensor_wire_geometry_log_price_charge val L TT p /\
        tr_tensor_layout_local M L f
        ==> tr_tensor_wire_geometry_log_price_charge val M (\y. TT (f y)) p`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_RES THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_PULL; COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_CONTRACT = prove
 (`!(A:S->bool) val d pen L M V p.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\ tr_tensor_layout_supp M SUBSET A /\
        tr_tensor_wire_geometry_log_price_charge val
          (tr_tensor_layout_prod L M) V p
        ==> tr_tensor_wire_geometry_log_price_charge val L
              (\x. vsum (tr_tensor_layout_fmt M) (\y. V (ixpair x y))) p`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_RES THEN
  MAP_EVERY EXISTS_TAC
   [`A:S->bool`; `d:S->S->real`; `pen:real`; `tr_tensor_layout_prod L (M:(S)layout)`;
    `V:idx->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD];
    MP_TAC(ISPECL [`complex_ring`; `L:(S)layout`; `M:(S)layout`; `V:idx->complex`]
      TR_TENSOR_LAYOUT_RES_CONTRACT) THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUM;
             TR_TENSOR_LAYOUT_FINITE]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP = prove
 (`(!(A:S->bool) s X. FINITE X /\ s IN A
                      ==> tr_tensor_layout_supp (tr_tensor_layout_atom s X) SUBSET A) /\
   (!(A:S->bool) L M. tr_tensor_layout_supp L SUBSET A /\
                      tr_tensor_layout_supp M SUBSET A
                      ==> tr_tensor_layout_supp (tr_tensor_layout_prod L M) SUBSET A) /\
   (!(A:S->bool) s t X. FINITE X /\ s IN A /\ t IN A
                        ==> tr_tensor_layout_supp (tr_tensor_layout_wire s t X)
                            SUBSET A)`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_ATOM; TR_TENSOR_LAYOUT_SUPP_PROD; tr_tensor_layout_wire]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_IXNUMS = prove
 (`tr_tensor_bits (ixnums 1) = &0 /\ tr_tensor_bits (ixnums 2) = &1`,
  ASM_SMT_TAC[TR_TENSOR_BITS_SUBSINGLETON; TR_BASIC_IN_IXNUMS; TR_TENSOR_BITS_BOOL; HAS_SIZE;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_WIRE = prove
 (`!(s:S) t X. FINITE X /\ ~(X = {})
               ==> tr_tensor_wire_geometry_log_price_nz
                     (tr_tensor_layout_wire s t X) (tr_tensor_wire complex_ring)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_wire_geometry_log_price_nz; TR_TENSOR_LAYOUT_REL_WIRE] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_WIRE_APPLY; COMPLEX_RING_CLAUSES; CX_INJ]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_TMUL = prove
 (`!(L:(S)layout) M TT U.
        tr_tensor_wire_geometry_log_price_nz (tr_tensor_layout_prod L M)
          (tr_tensor_tmul complex_ring TT U) <=>
        tr_tensor_wire_geometry_log_price_nz L TT /\
        tr_tensor_wire_geometry_log_price_nz M U`,
  REWRITE_TAC[tr_tensor_wire_geometry_log_price_nz; TR_TENSOR_LAYOUT_REL_PROD;
              TR_BASIC_EXISTS_IN_IXPROD; TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR;
              COMPLEX_RING_CLAUSES; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
  MESON_TAC[]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_MUL = prove
 (`!(A:S->bool) val d pen L TT TT' p q.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\
        tr_tensor_wire_geometry_log_price_charge val L TT p /\
        tr_tensor_wire_geometry_log_price_charge val L TT' q
        ==> tr_tensor_wire_geometry_log_price_charge val L
              (\x. TT x * TT' x) (p + q)`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_prod L (L:(S)layout)`; `tr_tensor_tmul complex_ring (TT:idx->complex) TT'`;
    `L:(S)layout`; `\x:idx. ixpair x x`; `p + q:real`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_PULL THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP] THEN
  REWRITE_TAC[TR_TENSOR_TMUL_APPLY; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; TR_TENSOR_LAYOUT_LOCAL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_wire_geometry_log_price_charge;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_TMUL;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_PULL_CONTRACT = prove
 (`!(A:S->bool) val d pen L1 T1 L2 T2 N M f1 f2 p q.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L1 SUBSET A /\ tr_tensor_layout_supp L2 SUBSET A /\
        tr_tensor_layout_supp N SUBSET A /\ tr_tensor_layout_supp M SUBSET A /\
        tr_tensor_wire_geometry_log_price_charge val L1 T1 p /\
        tr_tensor_wire_geometry_log_price_charge val L2 T2 q /\
        tr_tensor_layout_local (tr_tensor_layout_prod N M) L1 f1 /\
        tr_tensor_layout_local (tr_tensor_layout_prod N M) L2 f2
        ==> tr_tensor_wire_geometry_log_price_charge val N
              (\x. vsum (tr_tensor_layout_fmt M)
                        (\y. T1 (f1 (ixpair x y)) * T2 (f2 (ixpair x y))))
              (p + q)`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`N:(S)layout`; `M:(S)layout`;
    `\w. (T1:idx->complex) ((f1:idx->idx) w) * T2 ((f2:idx->idx) w)`; `p + q:real`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_CONTRACT THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_MUL THEN
  MAP_EVERY EXISTS_TAC [`A:S->bool`; `d:S->S->real`; `pen:real`] THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP] THEN
  CONJ_TAC THEN MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_PULL THENL
   [MAP_EVERY EXISTS_TAC [`A:S->bool`; `d:S->S->real`; `pen:real`; `L1:(S)layout`];
    MAP_EVERY EXISTS_TAC [`A:S->bool`; `d:S->S->real`; `pen:real`; `L2:(S)layout`]] THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_WINNER = prove
 (`!(A:S->bool) val d pen L TT TT'.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\
        tr_tensor_wire_geometry_log_price_nz L (\x. TT x + TT' x)
        ==> (tr_tensor_wire_geometry_log_price_nz L TT /\
             val L (\x. TT x + TT' x) <= val L TT + pen) \/
            (tr_tensor_wire_geometry_log_price_nz L TT' /\
             val L (\x. TT x + TT' x) <= val L TT' + pen)`,
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS; tr_tensor_wire_geometry_log_price_nz;
    COMPLEX_ADD_RID; COMPLEX_ADD_LID]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_ADD = prove
 (`!(A:S->bool) val d pen L TT TT' p q.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\
        tr_tensor_wire_geometry_log_price_charge val L TT p /\
        tr_tensor_wire_geometry_log_price_charge val L TT' q
        ==> tr_tensor_wire_geometry_log_price_charge val L
              (\x. TT x + TT' x) (max p q + pen)`,
  ASM_SMT_TAC[tr_tensor_wire_geometry_log_price_charge;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_WINNER]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_WIRE_CHARGE = prove
 (`!(A:S->bool) val d pen a b X.
        tr_tensor_wire_geometry_log_price A val d pen /\
        a IN A /\ b IN A /\ FINITE X /\ ~(X = {})
        ==> tr_tensor_wire_geometry_log_price_charge val
              (tr_tensor_layout_wire a b X) (tr_tensor_wire complex_ring)
              (d a b * tr_tensor_bits X)`,
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS;
              tr_tensor_wire_geometry_log_price_charge]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXNUMS_NONEMPTY = prove
 (`!n. ~(n = 0) ==> ~(ixnums n = {}) /\ Ixn 0 IN ixnums n`,
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; TR_BASIC_IN_IXNUMS] THEN
  MESON_TAC[ARITH_RULE `~(n = 0) ==> 0 < n`]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_AT_CHARGE = prove
 (`!(A:S->bool) val d pen L a TT.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\ a IN A /\
        tr_tensor_layout_at L a TT
        ==> tr_tensor_wire_geometry_log_price_charge val L TT (&0)`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC [`a:S`; `a:S`; `ixnums 1`]
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_WIRE_CHARGE THEN
  REWRITE_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_IXNUMS; REAL_MUL_RZERO] THEN
  DISCH_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_wire (a:S) a (ixnums 1)`; `tr_tensor_wire complex_ring`; `L:(S)layout`;
    `\y. ring_mul complex_ring
           (tr_tensor_wire complex_ring (ixpair (Ixn 0) (Ixn 0)))
           ((TT:idx->complex) y)`; `&0`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_RES THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; TR_BASIC_FINITE_IXNUMS;
    TR_TENSOR_LAYOUT_RES_PULL_MUL; COMPLEX_RING_CLAUSES; IN_UNIV; TR_TENSOR_LAYOUT_LOCAL_CONST;
    TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_AT_PURE;
    TR_TENSOR_WIRE_APPLY; COMPLEX_MUL_LID; ETA_AX;
      TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXNUMS_NONEMPTY; ARITH_EQ]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SEND = prove
 (`!(A:S->bool) val d pen L a b Y TT f p.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\ a IN A /\ b IN A /\
        FINITE Y /\ ~(Y = {}) /\
        tr_tensor_wire_geometry_log_price_charge val
          (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y)) TT p /\
        tr_tensor_layout_at L a f /\
        (!x. x IN tr_tensor_layout_fmt L ==> f x IN Y)
        ==> tr_tensor_wire_geometry_log_price_charge val L
              (\x. TT (ixpair x (f x))) (p + d a b * tr_tensor_bits Y)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`A:S->bool`; `d:S->S->real`; `pen:real`;
    `\x. vsum (tr_tensor_layout_fmt (tr_tensor_layout_atom (b:S) Y))
          (\w. (\z. (TT:idx->complex) z *
                    (\z. tr_tensor_wire complex_ring
                           (ixpair ((f:idx->idx) (ixfst z)) (ixsnd z))) z)
               (ixpair x w))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_CONTRACT THEN
    MAP_EVERY EXISTS_TAC [`A:S->bool`; `d:S->S->real`; `pen:real`] THEN
    ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP] THEN
    MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_MUL THEN
    MAP_EVERY EXISTS_TAC [`A:S->bool`; `d:S->S->real`; `pen:real`] THEN
    ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP] THEN
    MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_PULL THEN
    MAP_EVERY EXISTS_TAC [`A:S->bool`; `d:S->S->real`; `pen:real`;
                          `tr_tensor_layout_wire (a:S) b Y`] THEN
    ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP;
      TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_WIRE_CHARGE; tr_tensor_layout_wire] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN EXISTS_TAC `L:(S)layout` THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_AT_LOCAL_ATOM];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IXPAIR; TR_TENSOR_WIRE_APPLY;
      COMPLEX_RING_CLAUSES; TR_TENSOR_VSUM_DELTA_LEMMA]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_MOVE_FIRST = prove
 (`!(A:S->bool) val d pen a b X L TT.
        tr_tensor_wire_geometry_log_price A val d pen /\
        a IN A /\ b IN A /\ FINITE X /\ ~(X = {}) /\
        tr_tensor_layout_supp L SUBSET A /\
        tr_tensor_wire_geometry_log_price_nz
          (tr_tensor_layout_prod (tr_tensor_layout_atom a X) L) TT
        ==> val (tr_tensor_layout_prod (tr_tensor_layout_atom a X) L) TT <=
            val (tr_tensor_layout_prod (tr_tensor_layout_atom b X) L) TT +
            d a b * tr_tensor_bits X`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_wire_geometry_log_price_charge
      (val:(S)layout->(idx->complex)->real)
      (tr_tensor_layout_prod (tr_tensor_layout_atom a X) L) TT
      (val (tr_tensor_layout_prod (tr_tensor_layout_atom b X) L) TT +
       d a b * tr_tensor_bits X)`
  MP_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[tr_tensor_wire_geometry_log_price_charge]] THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`A:S->bool`; `d:S->S->real`; `pen:real`;
    `\x. (TT:idx->complex) (ixpair (ixfst x) (ixsnd x))`] THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP] THEN CONJ_TAC THENL
   [ALL_TAC; SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_FST_SND]] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_prod (tr_tensor_layout_atom a X) (L:(S)layout)`; `a:S`; `b:S`;
    `X:idx->bool`; `\z. (TT:idx->complex) (ixpair (ixsnd z) (ixsnd (ixfst z)))`; `ixfst`;
    `(val:(S)layout->(idx->complex)->real)
       (tr_tensor_layout_prod (tr_tensor_layout_atom b X) L) TT`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SEND THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; TR_BASIC_IXPAIR] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_PULL THEN
    MAP_EVERY EXISTS_TAC
     [`A:S->bool`; `d:S->S->real`; `pen:real`;
      `tr_tensor_layout_prod (tr_tensor_layout_atom b X) (L:(S)layout)`] THEN
    ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP;
                 TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_BOUND] THEN
    TR_TENSOR_LAYOUT_LOCAL_TAC;
    ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM] THEN
    MESON_TAC[TR_BASIC_IXPROD_FST_SND]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_EQUIV = prove
 (`!(A:S->bool) val d pen L TT M U e e'.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\ tr_tensor_layout_supp M SUBSET A /\
        tr_tensor_layout_local M L e /\ tr_tensor_layout_local L M e' /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y = TT (e y)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U (e' x)) /\
        tr_tensor_wire_geometry_log_price_nz L TT
        ==> tr_tensor_wire_geometry_log_price_nz M U /\ val M U = val L TT`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_layout_res complex_ring (L:(S)layout) TT M (U:idx->complex) /\
                tr_tensor_layout_res complex_ring M U L (TT:idx->complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_CONGR; TR_TENSOR_LAYOUT_RES_PULL; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_RES_NZ;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_EQUIV_PULL = prove
 (`!(A:S->bool) val d pen L TT M e e'.
        tr_tensor_layout_local M L e /\ tr_tensor_layout_local L M e' /\
        (!x. x IN tr_tensor_layout_fmt L ==> e (e' x) = x) /\
        tr_tensor_wire_geometry_log_price_nz L TT
        ==> tr_tensor_wire_geometry_log_price_nz M (\y. TT (e y)) /\
            (tr_tensor_wire_geometry_log_price A val d pen /\
             tr_tensor_layout_supp L SUBSET A /\ tr_tensor_layout_supp M SUBSET A
             ==> val M (\y. TT (e y)) = val L TT)`,
  ASM_SMT_TAC[tr_tensor_wire_geometry_log_price_nz; TR_TENSOR_LAYOUT_LOCAL_IN;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_EQUIV]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_TRIANGLE = prove
 (`!(A:S->bool) val d pen a b c.
        tr_tensor_wire_geometry_log_price A val d pen /\
        a IN A /\ b IN A /\ c IN A
        ==> d a c <= d a b + d b c`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`a:S`; `b:S`; `ixnums 2`; `tr_tensor_layout_atom (c:S) (ixnums 2)`;
    `tr_tensor_wire complex_ring`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_MOVE_FIRST THEN
  ASM_SMT_TAC[tr_tensor_layout_wire; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; TR_BASIC_FINITE_IXNUMS;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_WIRE; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_IXNUMS;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXNUMS_NONEMPTY]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_COMM = prove
 (`!(A:S->bool) val d pen a b.
        tr_tensor_wire_geometry_log_price A val d pen /\ a IN A /\ b IN A
        ==> d a b = d b a`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_wire (a:S) b (ixnums 2)`; `tr_tensor_wire complex_ring`;
    `tr_tensor_layout_wire (b:S) a (ixnums 2)`; `tr_tensor_wire complex_ring`;
    `\p:idx. ixpair (ixsnd p) (ixfst p)`; `\p:idx. ixpair (ixsnd p) (ixfst p)`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_EQUIV THEN
  FIRST_ASSUM(MP_TAC o el 5 o CONJUNCTS o
    MATCH_MP TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS) THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; TR_BASIC_FINITE_IXNUMS;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_WIRE;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_IXNUMS; REAL_MUL_RID;
                 TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXNUMS_NONEMPTY; ARITH_EQ] THEN
  DISCH_TAC THEN ANTS_TAC THENL
   [REWRITE_TAC[TR_TENSOR_WIRE_APPLY; EQ_SYM_EQ; tr_tensor_layout_wire] THEN
    CONJ_TAC THEN TR_TENSOR_LAYOUT_LOCAL_TAC;
    SIMP_TAC[]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SELF = prove
 (`!(A:S->bool) val d pen a.
        tr_tensor_wire_geometry_log_price A val d pen /\ a IN A
        ==> d a a = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `2` TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXNUMS_NONEMPTY) THEN
  REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_wire (a:S) a (ixnums 2)`; `a:S`; `tr_tensor_wire complex_ring`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_AT_CHARGE THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; TR_BASIC_FINITE_IXNUMS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_IN; TR_TENSOR_LAYOUT_REL_WIRE;
                TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXPROD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o el 5 o CONJUNCTS o
    MATCH_MP TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS) THEN
  ASM_SMT_TAC[tr_tensor_wire_geometry_log_price_charge; TR_BASIC_FINITE_IXNUMS;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_WIRE; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_IXNUMS;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_TRIANGLE]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NONNEG = prove
 (`!(A:S->bool) val d pen a b.
        tr_tensor_wire_geometry_log_price A val d pen /\ a IN A /\ b IN A
        ==> &0 <= d a b`,
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_TRIANGLE;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_COMM]);;

let tr_tensor_wire_geometry_log_price_cost = new_definition
 `tr_tensor_wire_geometry_log_price_cost (d:S->S->real) x y z w p p' t u v =
    t * (d x p + d y p') + u * (d z p + d w p') + v * d p p'`;;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CENTERED = prove
 (`!(A:S->bool) val d pen L (X:idx->bool) (Y:idx->bool)
    (Fn:idx->idx->idx->complex) (i:idx->idx) (j:idx->idx) (r:idx->idx) x y p.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_layout_supp L SUBSET A /\ x IN A /\ y IN A /\ p IN A /\
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\
        tr_tensor_layout_at L x i /\ tr_tensor_layout_at L y j /\
        tr_tensor_layout_at L p r /\
        (!a. a IN tr_tensor_layout_fmt L ==> i a IN X /\ j a IN Y)
        ==> tr_tensor_wire_geometry_log_price_charge val L
              (\a. Fn (i a) (j a) (r a))
              (d x p * tr_tensor_bits X + d y p * tr_tensor_bits Y)`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`L:(S)layout`; `y:S`; `p:S`; `Y:idx->bool`;
    `\b. (Fn:idx->idx->idx->complex) ((i:idx->idx) (ixfst b)) (ixsnd b)
           ((r:idx->idx) (ixfst b))`; `j:idx->idx`;
    `(d:S->S->real) x p * tr_tensor_bits (X:idx->bool)`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SEND THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_prod L (tr_tensor_layout_atom (p:S) Y)`; `x:S`; `p:S`; `X:idx->bool`;
    `\b. (Fn:idx->idx->idx->complex) (ixsnd b) (ixsnd (ixfst b))
           ((r:idx->idx) (ixfst (ixfst b)))`; `\b. (i:idx->idx) (ixfst b)`; `&0`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SEND THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; TR_BASIC_IXPAIR;
               REAL_ADD_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_AT_CHARGE THEN
    MAP_EVERY EXISTS_TAC [`A:S->bool`; `d:S->S->real`; `pen:real`; `p:S`] THEN
    ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; tr_tensor_layout_at;
      TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PULL THEN EXISTS_TAC `L:(S)layout` THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
                 TR_BASIC_IXPAIR]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_AT_TAC =
  ASM_SIMP_TAC[tr_tensor_layout_at; tr_tensor_layout_wire;
               TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM];;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FMT_TAC =
  ASM_SIMP_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_LAYOUT_REL_ATOM] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
              TR_BASIC_IXPAIR] THEN
  SIMP_TAC[];;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP_TAC =
  REPEAT((MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP))
          THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP)) ORELSE
         MATCH_MP_TAC(CONJUNCT1 TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP)) THEN
  ASM_REWRITE_TAC[];;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_ATFMT_TAC =
  REPEAT CONJ_TAC THEN
  (fun (asl,w as g) ->
     let has c = can (find_term (fun t -> try fst(dest_const t) = c
                                          with Failure _ -> false)) w in
     if has "tr_tensor_layout_supp" then TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP_TAC g
     else if has "tr_tensor_layout_at" then TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_AT_TAC g
     else TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FMT_TAC g);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CUT = prove
 (`!(A:S->bool) val d pen (X:idx->bool) (Y:idx->bool) (R:idx->bool)
    (fl:idx->idx->idx->complex) (fr:idx->idx->idx->complex) x y z w p p'.
        tr_tensor_wire_geometry_log_price A val d pen /\
        x IN A /\ y IN A /\ z IN A /\ w IN A /\ p IN A /\ p' IN A /\
        FINITE X /\ FINITE Y /\ FINITE R
        ==> tr_tensor_wire_geometry_log_price_charge val
              (tr_tensor_layout_prod (tr_tensor_layout_wire x y X)
                                     (tr_tensor_layout_wire z w Y))
              (\q. vsum R (\r. fl (ixfst (ixfst q)) (ixfst (ixsnd q)) r *
                               fr (ixsnd (ixfst q)) (ixsnd (ixsnd q)) r))
              (tr_tensor_wire_geometry_log_price_cost d x y z w p p'
                 (tr_tensor_bits X) (tr_tensor_bits Y) (tr_tensor_bits R))`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> ASM_CASES_TAC t THENL
    [ASM_SIMP_TAC[tr_tensor_wire_geometry_log_price_charge;
                  tr_tensor_wire_geometry_log_price_nz; TR_TENSOR_LAYOUT_REL_PROD;
                    TR_TENSOR_LAYOUT_REL_WIRE;
                  TR_BASIC_IN_IXPROD; NOT_IN_EMPTY];
     ALL_TAC])
   [`X:idx->bool = {}`; `Y:idx->bool = {}`] THEN
  ASM_CASES_TAC `R:idx->bool = {}` THENL
   [ASM_SMT_TAC[tr_tensor_wire_geometry_log_price_charge;
                tr_tensor_wire_geometry_log_price_nz; VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_prod
       (tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                              (tr_tensor_layout_wire z w Y))
       (tr_tensor_layout_atom p R)`; `X:idx->bool`; `Y:idx->bool`; `fl:idx->idx->idx->complex`;
    `\a:idx. ixfst(ixfst(ixfst a))`; `\a:idx. ixfst(ixsnd(ixfst a))`; `ixsnd`; `x:S`; `z:S`;
    `p:S`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CENTERED THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP] THEN ANTS_TAC THENL
   [TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_ATFMT_TAC;
    DISCH_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_prod
      (tr_tensor_layout_prod
       (tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                              (tr_tensor_layout_wire z w Y))
       (tr_tensor_layout_atom p R)) (tr_tensor_layout_atom p' R)`; `X:idx->bool`; `Y:idx->bool`;
    `fr:idx->idx->idx->complex`; `\a:idx. ixsnd(ixfst(ixfst(ixfst a)))`;
    `\a:idx. ixsnd(ixsnd(ixfst(ixfst a)))`; `ixsnd`; `y:S`; `w:S`; `p':S`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CENTERED THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_ATFMT_TAC;
    DISCH_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_prod
       (tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                              (tr_tensor_layout_wire z w Y))
       (tr_tensor_layout_atom p R)`; `p:S`; `p':S`; `R:idx->bool`;
    `\a:idx. (fr:idx->idx->idx->complex)
               (ixsnd(ixfst(ixfst(ixfst a)))) (ixsnd(ixsnd(ixfst(ixfst a))))
               (ixsnd a)`; `ixsnd`; `(d:S->S->real) y p' * tr_tensor_bits (X:idx->bool) +
                                     d w p' * tr_tensor_bits (Y:idx->bool)`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SEND THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP] THEN ANTS_TAC THENL
   [TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_ATFMT_TAC;
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN DISCH_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_prod
       (tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                              (tr_tensor_layout_wire z w Y))
       (tr_tensor_layout_atom p R)`;
    `\a:idx. (fl:idx->idx->idx->complex)
               (ixfst(ixfst(ixfst a))) (ixfst(ixsnd(ixfst a))) (ixsnd a)`;
    `tr_tensor_layout_prod
       (tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                              (tr_tensor_layout_wire z w Y))
       (tr_tensor_layout_atom p R)`;
    `\a:idx. (fr:idx->idx->idx->complex)
               (ixsnd(ixfst(ixfst a))) (ixsnd(ixsnd(ixfst a))) (ixsnd a)`;
    `tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                           (tr_tensor_layout_wire z w Y)`; `tr_tensor_layout_atom (p:S) R`;
    `\a:idx. a`; `\a:idx. a`; `(d:S->S->real) x p * tr_tensor_bits (X:idx->bool) +
                               d z p * tr_tensor_bits (Y:idx->bool)`;
    `((d:S->S->real) y p' * tr_tensor_bits (X:idx->bool) +
      d w p' * tr_tensor_bits (Y:idx->bool)) + d p p' * tr_tensor_bits (R:idx->bool)`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_PULL_CONTRACT THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; TR_TENSOR_LAYOUT_REL_ATOM;
               TR_TENSOR_LAYOUT_LOCAL_ID; TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[tr_tensor_wire_geometry_log_price_cost]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CUT_REV = prove
 (`!(A:S->bool) val d pen (X:idx->bool) (Y:idx->bool) (R:idx->bool)
    (gl:idx->idx->idx->complex) (gr:idx->idx->idx->complex) x y z w m m'.
        tr_tensor_wire_geometry_log_price A val d pen /\
        x IN A /\ y IN A /\ z IN A /\ w IN A /\ m IN A /\ m' IN A /\
        FINITE X /\ FINITE Y /\ FINITE R
        ==> tr_tensor_wire_geometry_log_price_charge val
              (tr_tensor_layout_prod (tr_tensor_layout_wire x y X)
                                     (tr_tensor_layout_wire z w Y))
              (\q. vsum R (\r. gl (ixfst (ixfst q)) (ixsnd (ixsnd q)) r *
                               gr (ixsnd (ixfst q)) (ixfst (ixsnd q)) r))
              (tr_tensor_wire_geometry_log_price_cost d x y w z m m'
                 (tr_tensor_bits X) (tr_tensor_bits Y) (tr_tensor_bits R))`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`X:idx->bool`; `Y:idx->bool`; `R:idx->bool`; `gl:idx->idx->idx->complex`;
    `gr:idx->idx->idx->complex`; `x:S`; `y:S`; `w:S`; `z:S`; `m:S`; `m':S`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CUT THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                           (tr_tensor_layout_wire w z Y)`;
    `\q. vsum R (\r. (gl:idx->idx->idx->complex) (ixfst (ixfst q))
                       (ixfst (ixsnd q)) r *
                     (gr:idx->idx->idx->complex) (ixsnd (ixfst q))
                       (ixsnd (ixsnd q)) r)`;
    `tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                           (tr_tensor_layout_wire z w Y)`;
    `\q:idx. ixpair (ixfst q) (ixpair (ixsnd (ixsnd q)) (ixfst (ixsnd q)))`;
    `tr_tensor_wire_geometry_log_price_cost d (x:S) y w z m m'
       (tr_tensor_bits (X:idx->bool)) (tr_tensor_bits (Y:idx->bool))
       (tr_tensor_bits (R:idx->bool))`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_PULL THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP_TAC;
      TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP_TAC;
      REWRITE_TAC[tr_tensor_layout_wire] THEN TR_TENSOR_LAYOUT_LOCAL_TAC];
    REWRITE_TAC[TR_BASIC_IXPAIR]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CROSSING_FINITE = prove
 (`!(A:S->bool) val d pen (X:idx->bool) (Y:idx->bool) (R:idx->bool)
    (R':idx->bool) (fl:idx->idx->idx->complex) (fr:idx->idx->idx->complex)
    (gl:idx->idx->idx->complex) (gr:idx->idx->idx->complex)
    x y z w p p' m m'.
        tr_tensor_wire_geometry_log_price A val d pen /\
        x IN A /\ y IN A /\ z IN A /\ w IN A /\ p IN A /\ p' IN A /\
        m IN A /\ m' IN A /\
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\
        FINITE R /\ FINITE R' /\
        (!i j a b. i IN X /\ j IN X /\ a IN Y /\ b IN Y
                   ==> (if i = j /\ a = b then Cx(&1) else Cx(&0)) =
                       vsum R (\r. fl i a r * fr j b r) +
                       vsum R' (\r. gl i b r * gr j a r))
        ==> d x y * tr_tensor_bits X + d z w * tr_tensor_bits Y <=
            max (tr_tensor_wire_geometry_log_price_cost d x y z w p p'
                   (tr_tensor_bits X) (tr_tensor_bits Y) (tr_tensor_bits R))
                (tr_tensor_wire_geometry_log_price_cost d x y w z m m'
                   (tr_tensor_bits X) (tr_tensor_bits Y) (tr_tensor_bits R')) +
            pen`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_wire_geometry_log_price_charge
      (val:(S)layout->(idx->complex)->real)
      (tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) y X)
                             (tr_tensor_layout_wire z w Y))
      (tr_tensor_tmul complex_ring (tr_tensor_wire complex_ring)
                                   (tr_tensor_wire complex_ring))
      (max (tr_tensor_wire_geometry_log_price_cost d x y z w p p'
              (tr_tensor_bits X) (tr_tensor_bits Y)
              (tr_tensor_bits (R:idx->bool)))
           (tr_tensor_wire_geometry_log_price_cost d x y w z m m'
              (tr_tensor_bits X) (tr_tensor_bits Y)
              (tr_tensor_bits (R':idx->bool))) +
       pen)`
  MP_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`A:S->bool`; `d:S->S->real`; `pen:real`;
      `\q. vsum R (\r. (fl:idx->idx->idx->complex) (ixfst (ixfst q)) (ixfst (ixsnd q)) r *
                       (fr:idx->idx->idx->complex) (ixsnd (ixfst q)) (ixsnd (ixsnd q)) r) +
           vsum R' (\r. (gl:idx->idx->idx->complex) (ixfst (ixfst q)) (ixsnd (ixsnd q)) r *
                        (gr:idx->idx->idx->complex) (ixsnd (ixfst q)) (ixfst (ixsnd q)) r)`] THEN
    ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP;
                 TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_WIRE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_ADD THEN
      MAP_EVERY EXISTS_TAC [`A:S->bool`; `d:S->S->real`] THEN
      ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CUT;
                   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CUT_REV;
                   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
                TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY;
                COMPLEX_RING_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_wire_geometry_log_price_charge;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_TMUL;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_WIRE] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`tr_tensor_layout_wire (x:S) y X`; `tr_tensor_layout_wire (z:S) w Y`;
    `tr_tensor_wire complex_ring`; `tr_tensor_wire complex_ring`] o
    el 3 o CONJUNCTS o MATCH_MP TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS) THEN
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_WIRE]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_ISUM_BIJ = prove
 (`!(e:idx->C) J (P:C->bool) g.
        BIJ e J P ==> isum P g = isum J (\r. g (e r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `P = IMAGE (e:idx->C) J` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[o_DEF]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_WORKS_TRANSFER = prove
 (`!(Lab:L->bool) (St:B->bool) (P:C->bool) (M:D->bool)
    (pl:L->B->C->int) (pr:L->B->C->int) (ml:L->B->D->int) (mr:L->B->D->int)
    eX eY eP eM.
     BIJ eX (ixnums (CARD Lab)) Lab /\ BIJ eY (ixnums (CARD St)) St /\
     BIJ eP (ixnums (CARD P)) P /\ BIJ eM (ixnums (CARD M)) M /\
     (!i j a b. i IN Lab /\ j IN Lab /\ a IN St /\ b IN St
                ==> isum P (\k. pl i a k * pr j b k) +
                    isum M (\k. ml i b k * mr j a k) =
                    (if i = j /\ a = b then &1 else &0))
     ==> !i j a b.
           i IN ixnums (CARD Lab) /\ j IN ixnums (CARD Lab) /\
           a IN ixnums (CARD St) /\ b IN ixnums (CARD St)
           ==> (if i = j /\ a = b then Cx(&1) else Cx(&0)) =
               vsum (ixnums (CARD P))
                 (\r. Cx(real_of_int(pl (eX i) (eY a) (eP r))) *
                      Cx(real_of_int(pr (eX j) (eY b) (eP r)))) +
               vsum (ixnums (CARD M))
                 (\r. Cx(real_of_int(ml (eX i) (eY b) (eM r))) *
                      Cx(real_of_int(mr (eX j) (eY a) (eM r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; VSUM_CX; GSYM CX_ADD; GSYM int_mul_th; GSYM int_isum;
    GSYM int_add_th] THEN
  MP_TAC(ISPECL [`eP:idx->C`; `ixnums (CARD (P:C->bool))`; `P:C->bool`;
                 `\k:C. (pl:L->B->C->int) (eX(i:idx)) (eY(a:idx)) k *
                        (pr:L->B->C->int) (eX(j:idx)) (eY(b:idx)) k`]
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_ISUM_BIJ) THEN
  MP_TAC(ISPECL [`eM:idx->D`; `ixnums (CARD (M:D->bool))`; `M:D->bool`;
                 `\k:D. (ml:L->B->D->int) (eX(i:idx)) (eY(b:idx)) k *
                        (mr:L->B->D->int) (eX(j:idx)) (eY(a:idx)) k`]
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_ISUM_BIJ) THEN
  ASM_SMT_TAC[BIJ; INJ]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LOG_SEQ_POS = prove
 (`!(k:num->num) l.
        ((\n. log(&(k n)) / log(&2) / &n) ---> l) sequentially /\ &0 < l
        ==> eventually (\n. ~(k n = 0)) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\n. log(&0) / log(&2) / &n) ---> &0) sequentially`
  (LABEL_TAC "z") THENL
   [MP_TAC(SPEC `log(&0) / log(&2)` (MATCH_MP REALLIM_LMUL REALLIM_1_OVER_N)) THEN
    REWRITE_TAC[real_div; REAL_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  UNDISCH_TAC `((\n. log(&((k:num->num) n)) / log(&2) / &n) ---> l) sequentially` THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `l / &2`) THEN ASM_SMT_TAC[REALLIM_SEQUENTIALLY]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_IXNUMS_GEN = prove
 (`!N. ~(N = 0) ==> tr_tensor_bits (ixnums N) = log(&N) / log(&2)`,
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXNUMS_NONEMPTY; TR_TENSOR_BITS_EQ;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_SEQ = prove
 (`!(k:num->num) l.
        ((\n. log(&(k n)) / log(&2) / &n) ---> l) sequentially /\ &0 < l
        ==> eventually (\n. ~(ixnums (k n) = {})) sequentially /\
            ((\n. tr_tensor_bits (ixnums (k n)) / &n) ---> l) sequentially`,
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LOG_SEQ_POS; REALLIM_TRANSFORM_EVENTUALLY;
              EVENTUALLY_MONO; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXNUMS_NONEMPTY;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_IXNUMS_GEN]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SHIFTED_SEQ = prove
 (`!(Lab:num->L->bool) (St:num->B->bool) (P:num->C->bool) (M:num->D->bool)
    t u v v'.
        (!n. FINITE(Lab n) /\ FINITE(St n) /\ FINITE(P n) /\ FINITE(M n)) /\
        (!n. ?pl pr ml mr.
               !i j a b. i IN Lab n /\ j IN Lab n /\ a IN St n /\ b IN St n
                         ==> isum (P n) (\k. pl i a k * pr j b k) +
                             isum (M n) (\k. ml i b k * mr j a k) =
                             (if i = j /\ a = b then &1 else &0)) /\
        ((\n. log(&(CARD(Lab n))) / log(&2) / &n) ---> t) sequentially /\
        ((\n. log(&(CARD(St n))) / log(&2) / &n) ---> u) sequentially /\
        ((\n. log(&(CARD(P n))) / log(&2) / &n) ---> v) sequentially /\
        ((\n. log(&(CARD(M n))) / log(&2) / &n) ---> v') sequentially /\
        &0 < t /\ &0 < u /\ &0 < v /\ &0 < v'
        ==> ?(X:num->idx->bool) (Y:num->idx->bool) (R:num->idx->bool)
             (R':num->idx->bool) (fl:num->idx->idx->idx->complex)
             (fr:num->idx->idx->idx->complex) (gl:num->idx->idx->idx->complex)
             (gr:num->idx->idx->idx->complex).
              (!n. FINITE(X n) /\ FINITE(Y n) /\ FINITE(R n) /\ FINITE(R' n)) /\
              eventually (\n. ~(X n = {}) /\ ~(Y n = {}) /\
                              ~(R n = {}) /\ ~(R' n = {})) sequentially /\
              (!n i j a b. i IN X n /\ j IN X n /\ a IN Y n /\ b IN Y n
                 ==> (if i = j /\ a = b then Cx(&1) else Cx(&0)) =
                     vsum (R n) (\r. fl n i a r * fr n j b r) +
                     vsum (R' n) (\r. gl n i b r * gr n j a r)) /\
              ((\n. tr_tensor_bits (X n) / &n) ---> t) sequentially /\
              ((\n. tr_tensor_bits (Y n) / &n) ---> u) sequentially /\
              ((\n. tr_tensor_bits (R n) / &n) ---> v) sequentially /\
              ((\n. tr_tensor_bits (R' n) / &n) ---> v') sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ?fl fr gl gr.
          !i j a b.
            i IN ixnums (CARD((Lab:num->L->bool) n)) /\
            j IN ixnums (CARD(Lab n)) /\
            a IN ixnums (CARD((St:num->B->bool) n)) /\
            b IN ixnums (CARD(St n))
            ==> (if i = j /\ a = b then Cx(&1) else Cx(&0)) =
                vsum (ixnums (CARD((P:num->C->bool) n)))
                     (\r. fl i a r * fr j b r) +
                vsum (ixnums (CARD((M:num->D->bool) n)))
                     (\r. gl i b r * gr j a r)`
  MP_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPEC `(Lab:num->L->bool) n` TR_TENSOR_ENUM_LEMMA) THEN
    MP_TAC(ISPEC `(St:num->B->bool) n` TR_TENSOR_ENUM_LEMMA) THEN
    MP_TAC(ISPEC `(P:num->C->bool) n` TR_TENSOR_ENUM_LEMMA) THEN
    MP_TAC(ISPEC `(M:num->D->bool) n` TR_TENSOR_ENUM_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `eM:idx->D`) THEN
    DISCH_THEN(X_CHOOSE_TAC `eP:idx->C`) THEN
    DISCH_THEN(X_CHOOSE_TAC `eY:idx->B`) THEN
    DISCH_THEN(X_CHOOSE_TAC `eX:idx->L`) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `pl:L->B->C->int`
     (X_CHOOSE_THEN `pr:L->B->C->int` (X_CHOOSE_THEN `ml:L->B->D->int`
       (X_CHOOSE_THEN `mr:L->B->D->int` ASSUME_TAC))) o SPEC `n:num`) THEN
    MAP_EVERY EXISTS_TAC
     [`\i a r. Cx(real_of_int((pl:L->B->C->int) (eX(i:idx)) (eY(a:idx)) (eP(r:idx))))`;
      `\j b r. Cx(real_of_int((pr:L->B->C->int) (eX(j:idx)) (eY(b:idx)) (eP(r:idx))))`;
      `\i b r. Cx(real_of_int((ml:L->B->D->int) (eX(i:idx)) (eY(b:idx)) (eM(r:idx))))`;
      `\j a r. Cx(real_of_int((mr:L->B->D->int) (eX(j:idx)) (eY(a:idx)) (eM(r:idx))))`] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_WORKS_TRANSFER THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `fl:num->idx->idx->idx->complex`
   (X_CHOOSE_THEN `fr:num->idx->idx->idx->complex`
   (X_CHOOSE_THEN `gl:num->idx->idx->idx->complex`
   (X_CHOOSE_THEN `gr:num->idx->idx->idx->complex` ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`\n. ixnums (CARD((Lab:num->L->bool) n))`;
    `\n. ixnums (CARD((St:num->B->bool) n))`;
    `\n. ixnums (CARD((P:num->C->bool) n))`;
    `\n. ixnums (CARD((M:num->D->bool) n))`;
    `fl:num->idx->idx->idx->complex`; `fr:num->idx->idx->idx->complex`;
    `gl:num->idx->idx->idx->complex`; `gr:num->idx->idx->idx->complex`] THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_SEQ; TR_BASIC_FINITE_IXNUMS;
    EVENTUALLY_AND]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SHIFTED = prove
 (`!t u e.
        &0 < t /\ &0 < u /\ --(t pow 2 + u pow 2) < e /\ e < t pow 2 + u pow 2
        ==> ?(X:num->idx->bool) (Y:num->idx->bool) (R:num->idx->bool)
             (R':num->idx->bool) (fl:num->idx->idx->idx->complex)
             (fr:num->idx->idx->idx->complex) (gl:num->idx->idx->idx->complex)
             (gr:num->idx->idx->idx->complex).
              (!n. FINITE(X n) /\ FINITE(Y n) /\ FINITE(R n) /\ FINITE(R' n)) /\
              eventually (\n. ~(X n = {}) /\ ~(Y n = {}) /\
                              ~(R n = {}) /\ ~(R' n = {})) sequentially /\
              (!n i j a b. i IN X n /\ j IN X n /\ a IN Y n /\ b IN Y n
                 ==> (if i = j /\ a = b then Cx(&1) else Cx(&0)) =
                     vsum (R n) (\r. fl n i a r * fr n j b r) +
                     vsum (R' n) (\r. gl n i b r * gr n j a r)) /\
              ((\n. tr_tensor_bits (X n) / &n) ---> t) sequentially /\
              ((\n. tr_tensor_bits (Y n) / &n) ---> u) sequentially /\
              ((\n. tr_tensor_bits (R n) / &n) --->
               sqrt(t pow 2 + u pow 2 + e)) sequentially /\
              ((\n. tr_tensor_bits (R' n) / &n) --->
               sqrt(t pow 2 + u pow 2 - e)) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:real`; `u:real`; `e:real`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_SCALED_DIMENSIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->num` (X_CHOOSE_THEN `ee:num->num`
    (X_CHOOSE_THEN `s:num->int` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC(ISPECL
   [`\n. tr_shared_spectral_books_fermion_label ((h:num->num) n)`;
    `\n. tr_shared_spectral_books_fermion_states (&((ee:num->num) n))`;
    `\n. tr_shared_spectral_books_fermion_channel ((h:num->num) n)
           (tr_shared_spectral_books_fermion_states
              (&((ee:num->num) n) + &(h n) + &2 * (s:num->int) n))`;
    `\n. tr_shared_spectral_books_fermion_channel ((h:num->num) n)
           (tr_shared_spectral_books_fermion_states
              (&((ee:num->num) n) + &(h n) - &2 * (s:num->int) n))`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SHIFTED_SEQ) THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_LABEL;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_CHANNEL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    X_CHOOSE_TAC `bm:(num->bool)->(num->bool)->int` (SPEC `(h:num->num) n`
      TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_LEFT_INVERSE) THEN
    MATCH_MP_TAC(REWRITE_RULE[tr_shared_spectral_books_fermion_factors_entry]
      TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_INTEGRAL_FACTORS) THEN
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFFICIENT_IDENTITY_PAIRING_BLOCK_MODE;
                TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_EQ_ZERO_OF_CARD_NE];
    MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_MAX_DIV = prove
 (`!a b c. &0 < c ==> max (a / c) (b / c) = max a b / c`,
  ASM_SMT_TAC[real_max; REAL_LE_DIV2_EQ]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CROSSING = prove
 (`!(A:S->bool) val d pen x y z w t u e p p' m m'.
        tr_tensor_wire_geometry_log_price A val d pen /\
        x IN A /\ y IN A /\ z IN A /\ w IN A /\
        p IN A /\ p' IN A /\ m IN A /\ m' IN A /\
        &0 < t /\ &0 < u /\ --(t pow 2 + u pow 2) < e /\ e < t pow 2 + u pow 2
        ==> t * d x y + u * d z w <=
            max (tr_tensor_wire_geometry_log_price_cost d x y z w p p' t u
                   (sqrt(t pow 2 + u pow 2 + e)))
                (tr_tensor_wire_geometry_log_price_cost d x y w z m m' t u
                   (sqrt(t pow 2 + u pow 2 - e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SHIFTED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:num->idx->bool` (X_CHOOSE_THEN `Y:num->idx->bool`
   (X_CHOOSE_THEN `R:num->idx->bool` (X_CHOOSE_THEN `R':num->idx->bool`
   (X_CHOOSE_THEN `fl:num->idx->idx->idx->complex`
   (X_CHOOSE_THEN `fr:num->idx->idx->idx->complex`
   (X_CHOOSE_THEN `gl:num->idx->idx->idx->complex`
   (X_CHOOSE_THEN `gr:num->idx->idx->idx->complex`
    STRIP_ASSUME_TAC)))))))) THEN
  MATCH_MP_TAC(REAL_ARITH
   `d1 * t + d2 * u <= mx + pen * &0 ==> t * d1 + u * d2 <= mx`) THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
  EXISTS_TAC `\n. (d:S->S->real) x y * (tr_tensor_bits ((X:num->idx->bool) n) / &n) +
                  d z w * (tr_tensor_bits ((Y:num->idx->bool) n) / &n)` THEN
  EXISTS_TAC
   `\n. max (tr_tensor_wire_geometry_log_price_cost d (x:S) y z w p p'
               (tr_tensor_bits ((X:num->idx->bool) n) / &n)
               (tr_tensor_bits ((Y:num->idx->bool) n) / &n)
               (tr_tensor_bits ((R:num->idx->bool) n) / &n))
            (tr_tensor_wire_geometry_log_price_cost d x y w z m m'
               (tr_tensor_bits (X n) / &n) (tr_tensor_bits (Y n) / &n)
               (tr_tensor_bits ((R':num->idx->bool) n) / &n)) +
        pen * inv(&n)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REALLIM_ADD; REALLIM_LMUL];
    MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_MAX THEN
      ASM_SIMP_TAC[tr_tensor_wire_geometry_log_price_cost; REALLIM_ADD; REALLIM_RMUL];
      MATCH_MP_TAC REALLIM_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `eventually (\n. ~((X:num->idx->bool) n = {}) /\ ~((Y:num->idx->bool) n = {}) /\
                    ~((R:num->idx->bool) n = {}) /\ ~((R':num->idx->bool) n = {}))
               sequentially` THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`(X:num->idx->bool) n`; `(Y:num->idx->bool) n`; `(R:num->idx->bool) n`;
    `(R':num->idx->bool) n`; `(fl:num->idx->idx->idx->complex) n`;
    `(fr:num->idx->idx->idx->complex) n`; `(gl:num->idx->idx->idx->complex) n`;
    `(gr:num->idx->idx->idx->complex) n`; `x:S`; `y:S`; `z:S`; `w:S`; `p:S`; `p':S`; `m:S`;
    `m':S`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CROSSING_FINITE THEN
  SUBGOAL_THEN
   `!a b c. tr_tensor_wire_geometry_log_price_cost (d:S->S->real) x y z w p p'
              (a / &n) (b / &n) (c / &n) =
            tr_tensor_wire_geometry_log_price_cost d x y z w p p' a b c / &n /\
            tr_tensor_wire_geometry_log_price_cost d x y w z m m'
              (a / &n) (b / &n) (c / &n) =
            tr_tensor_wire_geometry_log_price_cost d x y w z m m' a b c / &n`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[tr_tensor_wire_geometry_log_price_cost; real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_MAX_DIV] THEN
  ABBREV_TAC
   `M = max (tr_tensor_wire_geometry_log_price_cost (d:S->S->real) x y z w p p'
               (tr_tensor_bits ((X:num->idx->bool) n))
               (tr_tensor_bits ((Y:num->idx->bool) n))
               (tr_tensor_bits ((R:num->idx->bool) n)))
            (tr_tensor_wire_geometry_log_price_cost d x y w z m m'
               (tr_tensor_bits (X n)) (tr_tensor_bits (Y n))
               (tr_tensor_bits ((R':num->idx->bool) n)))` THEN
  MP_TAC(SPECL
   [`(d:S->S->real) x y * tr_tensor_bits ((X:num->idx->bool) n) +
     d z w * tr_tensor_bits ((Y:num->idx->bool) n)`; `M + pen:real`;
    `inv(&n)`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Landscapes of two-leg placement costs.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wire_geometry_log_price_placed = new_definition
 `tr_tensor_wire_geometry_log_price_placed (X:idx->bool) (Z:idx->bool)
                                           (L:(S)layout) (x:S) (y:S) =
    tr_tensor_layout_prod (tr_tensor_layout_atom x X)
      (tr_tensor_layout_prod (tr_tensor_layout_atom y Z) L)`;;

let tr_tensor_wire_geometry_log_price_landscape = new_definition
 `tr_tensor_wire_geometry_log_price_landscape (A:S->bool)
     (val:(S)layout->(idx->complex)->real) (f:S->S->real) <=>
    ?X Z L TT k b.
      FINITE X /\ FINITE Z /\ tr_tensor_layout_supp L SUBSET A /\
      (?w. w IN ixprod X (ixprod Z (tr_tensor_layout_fmt L)) /\
           ~(TT w = Cx(&0))) /\
      &0 < k /\
      (!x y. x IN A /\ y IN A
             ==> val (tr_tensor_wire_geometry_log_price_placed X Z L x y) TT =
                 k * f x y + b)`;;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED = prove
 (`!(A:S->bool) X Z L x y.
        FINITE X /\ FINITE Z
        ==> tr_tensor_layout_fmt
              (tr_tensor_wire_geometry_log_price_placed X Z L x y) =
            ixprod X (ixprod Z (tr_tensor_layout_fmt L)) /\
            (x IN A /\ y IN A /\ tr_tensor_layout_supp L SUBSET A
             ==> tr_tensor_layout_supp
                   (tr_tensor_wire_geometry_log_price_placed X Z L x y)
                 SUBSET A)`,
  SIMP_TAC[tr_tensor_wire_geometry_log_price_placed; TR_TENSOR_LAYOUT_REL_PROD;
           TR_TENSOR_LAYOUT_REL_ATOM] THEN
  REPEAT STRIP_TAC THEN TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP_TAC);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUBSINGLE = prove
 (`tr_tensor_layout_fmt (tr_tensor_layout_subsingle (ixnums 1):(S)layout) =
   ixnums 1 /\
   (!s x y. tr_tensor_layout_rel (tr_tensor_layout_subsingle (ixnums 1):(S)layout)
              s x y <=> x IN ixnums 1 /\ y IN ixnums 1) /\
   tr_tensor_layout_supp (tr_tensor_layout_subsingle (ixnums 1):(S)layout) = {}`,
  MP_TAC(ISPEC `ixnums 1` (INST_TYPE [`:S`,`:S`] TR_TENSOR_LAYOUT_REL_SUBSINGLE)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS];
    STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_layout_supp] THEN SET_TAC[]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_D = prove
 (`!(A:S->bool) val d pen.
        tr_tensor_wire_geometry_log_price A val d pen
        ==> tr_tensor_wire_geometry_log_price_landscape A val d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_log_price_landscape] THEN
  MAP_EVERY EXISTS_TAC
   [`ixnums 2`; `ixnums 2`; `tr_tensor_layout_subsingle (ixnums 1):(S)layout`;
    `\w. tr_tensor_wire complex_ring (ixpair (ixfst w) (ixfst (ixsnd w)))`;
    `&1`; `&0`] THEN
  REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUBSINGLE;
              EMPTY_SUBSET; REAL_LT_01; REAL_MUL_LID; REAL_ADD_RID] THEN
  MP_TAC(SPEC `2` TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXNUMS_NONEMPTY) THEN
  MP_TAC(SPEC `1` TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXNUMS_NONEMPTY) THEN
  REWRITE_TAC[ARITH_EQ] THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `ixpair (Ixn 0) (ixpair (Ixn 0) (Ixn 0))` THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR; TR_TENSOR_WIRE_APPLY;
                COMPLEX_RING_CLAUSES; CX_INJ];
    ALL_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_wire (x:S) y (ixnums 2)`; `tr_tensor_wire complex_ring`;
    `tr_tensor_wire_geometry_log_price_placed (ixnums 2) (ixnums 2)
       (tr_tensor_layout_subsingle (ixnums 1):(S)layout) x y`;
    `\w. tr_tensor_wire complex_ring (ixpair (ixfst w) (ixfst (ixsnd w)))`;
    `\w:idx. ixpair (ixfst w) (ixfst (ixsnd w))`;
    `\v:idx. ixpair (ixfst v) (ixpair (ixsnd v) (Ixn 0))`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_EQUIV THEN
  FIRST_ASSUM(MP_TAC o el 5 o CONJUNCTS o
    MATCH_MP TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS) THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; TR_BASIC_FINITE_IXNUMS;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_WIRE; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BITS_IXNUMS;
    REAL_MUL_RID; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUBSINGLE; EMPTY_SUBSET; TR_BASIC_IXPAIR;
    tr_tensor_layout_local; tr_tensor_wire_geometry_log_price_placed; tr_tensor_layout_wire] THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
           TR_BASIC_FINITE_IXNUMS; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUBSINGLE;
           TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let tr_tensor_wire_geometry_log_price_pull_to = new_definition
 `tr_tensor_wire_geometry_log_price_pull_to (A:S->bool) (d:S->S->real) a b
    (f:S->S->real) g c <=>
    !x t y. x IN A /\ y IN A /\ &0 <= t /\ t <= &1 /\
            tr_tensor_wire_geometry_between d a b x t
            ==> g x y <= f x y /\ g x y <= f b y + (&1 - t) * c`;;

let tr_tensor_wire_geometry_log_price_split_goal = new_definition
 `tr_tensor_wire_geometry_log_price_split_goal (A:S->bool)
    (val:(S)layout->(idx->complex)->real) d f a b x y c e <=>
    ?g. tr_tensor_wire_geometry_log_price_landscape A val g /\
        f x y <= g x y + e /\
        (tr_tensor_wire_geometry_log_price_pull_to A d a b f g (c + e) \/
         tr_tensor_wire_geometry_log_price_pull_to A d b a f g (--c + e))`;;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NULL_PULL = prove
 (`!(A:S->bool) val d pen f X Z L TT k b a bb c.
        tr_tensor_wire_geometry_log_price A val d pen /\
        FINITE X /\ FINITE Z /\ tr_tensor_layout_supp L SUBSET A /\
        (?w. w IN ixprod X (ixprod Z (tr_tensor_layout_fmt L)) /\
             ~(TT w = Cx(&0))) /\ &0 < k /\
        (!x y. x IN A /\ y IN A
               ==> val (tr_tensor_wire_geometry_log_price_placed X Z L x y) TT =
                   k * f x y + b) /\
        a IN A /\ bb IN A /\ d a bb = &0 /\ &0 <= c
        ==> tr_tensor_wire_geometry_log_price_pull_to A d a bb f f c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_log_price_pull_to; REAL_LE_REFL;
              tr_tensor_wire_geometry_between] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(X:idx->bool = {})` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXPROD]) THEN SET_TAC[];
    ALL_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`x:S`; `bb:S`; `X:idx->bool`; `tr_tensor_layout_prod (tr_tensor_layout_atom (y:S) Z) L`;
    `TT:idx->complex`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_MOVE_FIRST THEN
  ASM_SIMP_TAC[GSYM tr_tensor_wire_geometry_log_price_placed;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_wire_geometry_log_price_nz;
                 TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED] THEN
    EXISTS_TAC `w:idx` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(f:S->S->real) x y <= f bb y` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
    EXISTS_TAC `k:real` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`&1 - t`; `c:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PULL_OF_ROUTES = prove
 (`!(A:S->bool) val d pen f g a b k u v c.
        tr_tensor_wire_geometry_log_price A val d pen /\
        a IN A /\ b IN A /\ &0 < k /\
        (v - u) * d a b <= k * c /\
        (!x y z. x IN A /\ y IN A /\ z IN A
                 ==> k * g x y + d a b * u <=
                     k * f z y + u * (d a x + d b z) + v * d x z)
        ==> tr_tensor_wire_geometry_log_price_pull_to A d a b f g c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_log_price_pull_to;
              tr_tensor_wire_geometry_between] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC []
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SELF THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC []
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_COMM THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:S`; `y:S`; `x:S`]) THEN
    ASM_SMT_TAC[REAL_LE_LCANCEL_IMP];
    MP_TAC(SPECL [`&1 - t`; `(v - u) * (d:S->S->real) a b`; `k * c:real`]
      REAL_LE_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
    ASM_SMT_TAC[]]);;

let tr_tensor_wire_geometry_log_price_insert_cut = new_definition
 `tr_tensor_wire_geometry_log_price_insert_cut (X:idx->bool) (TT:idx->complex)
    (V:idx->complex) =
    \w. vsum X (\j. TT (ixpair j (ixpair (ixfst (ixsnd w))
                                         (ixfst (ixsnd (ixsnd w))))) *
                    V (ixpair (ixpair (ixfst w) j) (ixsnd (ixsnd (ixsnd w)))))`;;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_INSERT = prove
 (`!(A:S->bool) val d pen X Z L Y TT V q x y z a b.
        tr_tensor_wire_geometry_log_price A val d pen /\
        FINITE X /\ FINITE Z /\ FINITE Y /\ tr_tensor_layout_supp L SUBSET A /\
        x IN A /\ y IN A /\ z IN A /\ a IN A /\ b IN A /\
        tr_tensor_wire_geometry_log_price_charge val
          (tr_tensor_layout_prod (tr_tensor_layout_wire x z X)
                                 (tr_tensor_layout_wire a b Y)) V q
        ==> tr_tensor_wire_geometry_log_price_charge val
              (tr_tensor_wire_geometry_log_price_placed X Z
                 (tr_tensor_layout_prod L (tr_tensor_layout_wire a b Y)) x y)
              (tr_tensor_wire_geometry_log_price_insert_cut X TT V)
              (val (tr_tensor_wire_geometry_log_price_placed X Z L z y) TT + q)`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_wire_geometry_log_price_placed X Z L (z:S) y`; `TT:idx->complex`;
    `tr_tensor_layout_prod (tr_tensor_layout_wire (x:S) z X)
                           (tr_tensor_layout_wire a b Y)`; `V:idx->complex`;
    `tr_tensor_wire_geometry_log_price_placed X Z
       (tr_tensor_layout_prod L (tr_tensor_layout_wire (a:S) b Y)) x y`;
    `tr_tensor_layout_atom (z:S) X`;
    `\w:idx. ixpair (ixsnd w)
               (ixpair (ixfst (ixsnd (ixfst w))) (ixfst (ixsnd (ixsnd (ixfst w)))))`;
    `\w:idx. ixpair (ixpair (ixfst (ixfst w)) (ixsnd w))
                    (ixsnd (ixsnd (ixsnd (ixfst w))))`;
    `(val:(S)layout->(idx->complex)->real)
       (tr_tensor_wire_geometry_log_price_placed X Z L z y) TT`; `q:real`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_PULL_CONTRACT THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP; TR_TENSOR_LAYOUT_REL_ATOM;
               TR_BASIC_IXPAIR; tr_tensor_wire_geometry_log_price_insert_cut;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_BOUND] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_log_price_placed; tr_tensor_layout_wire] THEN
  CONJ_TAC THEN TR_TENSOR_LAYOUT_LOCAL_TAC);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PRICE_INSERT_SUM = prove
 (`!(A:S->bool) val d pen X Z L Y TT V V' x y a b.
        tr_tensor_wire_geometry_log_price A val d pen /\
        FINITE X /\ FINITE Z /\ FINITE Y /\ ~(Y = {}) /\
        tr_tensor_layout_supp L SUBSET A /\
        x IN A /\ y IN A /\ a IN A /\ b IN A /\
        tr_tensor_wire_geometry_log_price_nz
          (tr_tensor_wire_geometry_log_price_placed X Z L x y) TT /\
        (!i j c e. i IN X /\ j IN X /\ c IN Y /\ e IN Y
                   ==> V (ixpair (ixpair i j) (ixpair c e)) +
                       V' (ixpair (ixpair i j) (ixpair c e)) =
                       (if i = j then Cx(&1) else Cx(&0)) *
                       (if c = e then Cx(&1) else Cx(&0)))
        ==> tr_tensor_wire_geometry_log_price_nz
              (tr_tensor_wire_geometry_log_price_placed X Z
                 (tr_tensor_layout_prod L (tr_tensor_layout_wire a b Y)) x y)
              (\w. tr_tensor_wire_geometry_log_price_insert_cut X TT V w +
                   tr_tensor_wire_geometry_log_price_insert_cut X TT V' w) /\
            val (tr_tensor_wire_geometry_log_price_placed X Z
                   (tr_tensor_layout_prod L (tr_tensor_layout_wire a b Y)) x y)
                (\w. tr_tensor_wire_geometry_log_price_insert_cut X TT V w +
                     tr_tensor_wire_geometry_log_price_insert_cut X TT V' w) =
            val (tr_tensor_wire_geometry_log_price_placed X Z L x y) TT +
            d a b * tr_tensor_bits Y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w1 w2 w3 c e.
      w1 IN X /\ w2 IN Z /\ w3 IN tr_tensor_layout_fmt (L:(S)layout) /\
      c IN Y /\ e IN Y
      ==> tr_tensor_wire_geometry_log_price_insert_cut X TT V
            (ixpair w1 (ixpair w2 (ixpair w3 (ixpair c e)))) +
          tr_tensor_wire_geometry_log_price_insert_cut X TT V'
            (ixpair w1 (ixpair w2 (ixpair w3 (ixpair c e)))) =
          (TT:idx->complex) (ixpair w1 (ixpair w2 w3)) *
          (if c = e then Cx(&1) else Cx(&0))`
  (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_wire_geometry_log_price_insert_cut; TR_BASIC_IXPAIR] THEN
    MP_TAC(ISPECL [`X:idx->bool`;
                   `\j. (TT:idx->complex) (ixpair j (ixpair w2 w3)) *
                        (if (c:idx) = e then Cx(&1) else Cx(&0))`; `w1:idx`]
      TR_TENSOR_VSUM_DELTA_LEMMA) THEN
    ASM_SMT_TAC[VSUM_ADD; VSUM_EQ; COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_AC];
    ALL_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_layout_prod (tr_tensor_wire_geometry_log_price_placed X Z L x y)
                           (tr_tensor_layout_wire (a:S) b Y)`;
    `tr_tensor_tmul complex_ring (TT:idx->complex) (tr_tensor_wire complex_ring)`;
    `tr_tensor_wire_geometry_log_price_placed X Z
       (tr_tensor_layout_prod L (tr_tensor_layout_wire (a:S) b Y)) x y`;
    `\w. tr_tensor_wire_geometry_log_price_insert_cut X TT V w +
         tr_tensor_wire_geometry_log_price_insert_cut X TT V' w`;
    `\w:idx. ixpair (ixpair (ixfst w) (ixpair (ixfst (ixsnd w))
                                              (ixfst (ixsnd (ixsnd w)))))
                    (ixsnd (ixsnd (ixsnd w)))`;
    `\v:idx. ixpair (ixfst (ixfst v))
               (ixpair (ixfst (ixsnd (ixfst v)))
                  (ixpair (ixsnd (ixsnd (ixfst v))) (ixsnd v)))`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_EQUIV THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_TMUL;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_WIRE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_wire_geometry_log_price_placed; tr_tensor_layout_wire] THEN
      TR_TENSOR_LAYOUT_LOCAL_TAC;
      REWRITE_TAC[tr_tensor_wire_geometry_log_price_placed; tr_tensor_layout_wire] THEN
      TR_TENSOR_LAYOUT_LOCAL_TAC;
      ALL_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED; TR_TENSOR_LAYOUT_REL_PROD;
                 TR_TENSOR_LAYOUT_REL_WIRE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
                TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY;
                COMPLEX_RING_CLAUSES] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_WIRE; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_PLACED = prove
 (`!X Z (L:(S)layout) x y x' y' TT.
        FINITE X /\ FINITE Z
        ==> (tr_tensor_wire_geometry_log_price_nz
               (tr_tensor_wire_geometry_log_price_placed X Z L x y) TT <=>
             tr_tensor_wire_geometry_log_price_nz
               (tr_tensor_wire_geometry_log_price_placed X Z L x' y') TT) /\
            (tr_tensor_wire_geometry_log_price_nz
               (tr_tensor_wire_geometry_log_price_placed X Z L x y) TT <=>
             ?w. w IN ixprod X (ixprod Z (tr_tensor_layout_fmt L)) /\
                 ~(TT w = Cx(&0)))`,
  SIMP_TAC[tr_tensor_wire_geometry_log_price_nz;
           TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SPLIT_WIN = prove
 (`!(A:S->bool) val d pen f X Z L TT k B Y V a b a' b' x0 y0 c ep v.
     tr_tensor_wire_geometry_log_price A val d pen /\
     FINITE X /\ FINITE Z /\ FINITE Y /\ tr_tensor_layout_supp L SUBSET A /\
     &0 < k /\
     (!x y. x IN A /\ y IN A
            ==> val (tr_tensor_wire_geometry_log_price_placed X Z L x y) TT =
                k * f x y + B) /\
     a IN A /\ b IN A /\ a' IN A /\ b' IN A /\ x0 IN A /\ y0 IN A /\
     d a' b' = d a b /\ pen <= k * ep /\
     tr_tensor_wire_geometry_log_price_nz
       (tr_tensor_wire_geometry_log_price_placed X Z
          (tr_tensor_layout_prod L (tr_tensor_layout_wire a b Y)) x0 y0)
       (tr_tensor_wire_geometry_log_price_insert_cut X TT V) /\
     (k * f x0 y0 + B) + d a b * tr_tensor_bits Y <=
     val (tr_tensor_wire_geometry_log_price_placed X Z
            (tr_tensor_layout_prod L (tr_tensor_layout_wire a b Y)) x0 y0)
         (tr_tensor_wire_geometry_log_price_insert_cut X TT V) + pen /\
     (v - tr_tensor_bits Y) * d a b <= k * c /\
     (!x z. x IN A /\ z IN A
            ==> tr_tensor_wire_geometry_log_price_charge val
                  (tr_tensor_layout_prod (tr_tensor_layout_wire x z X)
                                         (tr_tensor_layout_wire a b Y)) V
                  (tr_tensor_wire_geometry_log_price_cost d x z a' b' x z
                     (tr_tensor_bits X) (tr_tensor_bits Y) v))
     ==> ?g. tr_tensor_wire_geometry_log_price_landscape A val g /\
             f x0 y0 <= g x0 y0 + ep /\
             tr_tensor_wire_geometry_log_price_pull_to A d a' b' f g c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. tr_tensor_wire_geometry_log_price_nz
            (tr_tensor_wire_geometry_log_price_placed X Z
               (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_wire a b Y))
               x y)
            (tr_tensor_wire_geometry_log_price_insert_cut X TT V)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_PLACED]; ALL_TAC] THEN
  EXISTS_TAC
   `\x y. ((val:(S)layout->(idx->complex)->real)
             (tr_tensor_wire_geometry_log_price_placed X Z
                (tr_tensor_layout_prod L (tr_tensor_layout_wire a b Y)) x y)
             (tr_tensor_wire_geometry_log_price_insert_cut X TT V) -
           (B + d a b * tr_tensor_bits Y)) / k` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_wire_geometry_log_price_landscape] THEN
    MAP_EVERY EXISTS_TAC
     [`X:idx->bool`; `Z:idx->bool`;
      `tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_wire a b Y)`;
      `tr_tensor_wire_geometry_log_price_insert_cut X TT V`;
      `k:real`; `B + (d:S->S->real) a b * tr_tensor_bits (Y:idx->bool)`] THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ;
                 TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_PLACED];
      REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `k:real` THEN
    ASM_SMT_TAC[REAL_DIV_LMUL];
    MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PULL_OF_ROUTES THEN
    MAP_EVERY EXISTS_TAC
     [`val:(S)layout->(idx->complex)->real`; `pen:real`; `k:real`;
      `tr_tensor_bits (Y:idx->bool)`; `v:real`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC []
      TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SELF THEN
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
     [`X:idx->bool`; `Z:idx->bool`; `L:(S)layout`; `Y:idx->bool`; `TT:idx->complex`;
      `V:idx->complex`;
      `tr_tensor_wire_geometry_log_price_cost (d:S->S->real) x z a' b' x z
         (tr_tensor_bits (X:idx->bool)) (tr_tensor_bits (Y:idx->bool)) v`;
      `x:S`; `y:S`; `z:S`; `a:S`; `b:S`]
     TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CHARGE_INSERT THEN
    ASM_SMT_TAC[tr_tensor_wire_geometry_log_price_charge; REAL_DIV_LMUL;
      tr_tensor_wire_geometry_log_price_cost]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SPLIT_FINITE = prove
 (`!(A:S->bool) val d pen f X Z L TT k B Y (R:idx->bool) (R':idx->bool)
    (fl:idx->idx->idx->complex) (fr:idx->idx->idx->complex)
    (gl:idx->idx->idx->complex) (gr:idx->idx->idx->complex) a b x0 y0 c ep.
     tr_tensor_wire_geometry_log_price A val d pen /\
     FINITE X /\ FINITE Z /\ tr_tensor_layout_supp L SUBSET A /\
     (?w. w IN ixprod X (ixprod Z (tr_tensor_layout_fmt L)) /\
          ~(TT w = Cx(&0))) /\
     &0 < k /\
     (!x y. x IN A /\ y IN A
            ==> val (tr_tensor_wire_geometry_log_price_placed X Z L x y) TT =
                k * f x y + B) /\
     FINITE Y /\ ~(Y = {}) /\ FINITE R /\ FINITE R' /\
     (!i j u v. i IN X /\ j IN X /\ u IN Y /\ v IN Y
                ==> (if i = j /\ u = v then Cx(&1) else Cx(&0)) =
                    vsum R (\r. fl i u r * fr j v r) +
                    vsum R' (\r. gl i v r * gr j u r)) /\
     a IN A /\ b IN A /\ x0 IN A /\ y0 IN A /\
     (tr_tensor_bits R - tr_tensor_bits Y) * d a b <= k * (c + ep) /\
     (tr_tensor_bits R' - tr_tensor_bits Y) * d a b <= k * (--c + ep) /\
     pen <= k * ep
     ==> tr_tensor_wire_geometry_log_price_split_goal A val d f a b x0 y0 c ep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `V = \q. vsum (R:idx->bool)
              (\r. (fl:idx->idx->idx->complex) (ixfst (ixfst q)) (ixfst (ixsnd q)) r *
                   (fr:idx->idx->idx->complex) (ixsnd (ixfst q)) (ixsnd (ixsnd q)) r)` THEN
  ABBREV_TAC
   `V' = \q. vsum (R':idx->bool)
               (\r. (gl:idx->idx->idx->complex) (ixfst (ixfst q)) (ixsnd (ixsnd q)) r *
                    (gr:idx->idx->idx->complex) (ixsnd (ixfst q)) (ixfst (ixsnd q)) r)` THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`X:idx->bool`; `Z:idx->bool`; `L:(S)layout`; `Y:idx->bool`; `TT:idx->complex`;
    `V:idx->complex`; `V':idx->complex`; `x0:S`; `y0:S`; `a:S`; `b:S`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PRICE_INSERT_SUM THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_PLACED]; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["V"; "V'"] THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
    MAP_EVERY X_GEN_TAC [`i:idx`; `j:idx`; `u:idx`; `v:idx`] THEN ASM_SMT_TAC[COMPLEX_MUL_LID;
      COMPLEX_MUL_LZERO];
    STRIP_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`tr_tensor_wire_geometry_log_price_placed X Z
       (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_wire (a:S) b Y)) x0 y0`;
    `tr_tensor_wire_geometry_log_price_insert_cut X TT V`;
    `tr_tensor_wire_geometry_log_price_insert_cut X TT V'`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_WINNER THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC [`b:S`; `a:S`]
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_COMM THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SUPP] THEN
  DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_log_price_split_goal] THEN STRIP_TAC THENL
   [TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
     [`f:S->S->real`; `X:idx->bool`; `Z:idx->bool`; `L:(S)layout`; `TT:idx->complex`; `k:real`;
      `B:real`; `Y:idx->bool`; `V:idx->complex`; `a:S`; `b:S`; `a:S`; `b:S`; `x0:S`; `y0:S`;
      `c + ep:real`; `ep:real`; `tr_tensor_bits (R:idx->bool)`]
     TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SPLIT_WIN;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
     [`f:S->S->real`; `X:idx->bool`; `Z:idx->bool`; `L:(S)layout`; `TT:idx->complex`; `k:real`;
      `B:real`; `Y:idx->bool`; `V':idx->complex`; `a:S`; `b:S`; `b:S`; `a:S`; `x0:S`; `y0:S`;
      `--c + ep:real`; `ep:real`; `tr_tensor_bits (R':idx->bool)`]
     TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SPLIT_WIN] THEN
  (ANTS_TAC THENL
    [MAP_EVERY EXPAND_TAC ["V"; "V'"] THEN
     ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CUT;
                  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CUT_REV];
     MESON_TAC[]]));;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LIM_EVENTUALLY = prove
 (`!(f:num->real) l b.
        (f ---> l) sequentially
        ==> (l < b ==> eventually (\n. f n < b) sequentially) /\
            (b < l ==> eventually (\n. b < f n) sequentially)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
  DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `b - l:real`);
    FIRST_X_ASSUM(MP_TAC o SPEC `l - b:real`)] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_UNBALANCED = prove
 (`!(X:idx->bool) c ep.
        FINITE X /\ ~(X = {}) /\ &0 < ep
        ==> eventually (\n.
              ?(Y:idx->bool) (R:idx->bool) (R':idx->bool)
               (fl:idx->idx->idx->complex) (fr:idx->idx->idx->complex)
               (gl:idx->idx->idx->complex) (gr:idx->idx->idx->complex).
                FINITE Y /\ ~(Y = {}) /\ FINITE R /\ FINITE R' /\
                (!i j u v. i IN ixpow X n /\ j IN ixpow X n /\ u IN Y /\ v IN Y
                   ==> (if i = j /\ u = v then Cx(&1) else Cx(&0)) =
                       vsum R (\r. fl i u r * fr j v r) +
                       vsum R' (\r. gl i v r * gr j u r)) /\
                tr_tensor_bits R <= tr_tensor_bits Y + (c + ep) * &n /\
                tr_tensor_bits R' <= tr_tensor_bits Y + (--c + ep) * &n)
             sequentially`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = max (tr_tensor_bits (X:idx->bool)) (abs c) + &1` THEN
  SUBGOAL_THEN `tr_tensor_bits (X:idx->bool) < t /\ abs c < t /\ &0 < t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u = max t (t pow 2 / (&2 * ep)) + &1` THEN
  SUBGOAL_THEN `t < u /\ t pow 2 < u * (&2 * ep)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `c pow 2 < t pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_LT_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < t pow 2 + u pow 2 + &2 * u * c /\ &0 < t pow 2 + u pow 2 - &2 * u * c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `u + c:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `u - c:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:real`; `u:real`; `&2 * u * c`]
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SHIFTED) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Zs:num->idx->bool` (X_CHOOSE_THEN `Ys:num->idx->bool`
   (X_CHOOSE_THEN `Rs:num->idx->bool` (X_CHOOSE_THEN `Rs':num->idx->bool`
   (X_CHOOSE_THEN `fls:num->idx->idx->idx->complex`
   (X_CHOOSE_THEN `frs:num->idx->idx->idx->complex`
   (X_CHOOSE_THEN `gls:num->idx->idx->idx->complex`
   (X_CHOOSE_THEN `grs:num->idx->idx->idx->complex`
    STRIP_ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN
   `sqrt(t pow 2 + u pow 2 + &2 * u * c) - u < c + ep /\
    sqrt(t pow 2 + u pow 2 - &2 * u * c) - u < --c + ep`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `s < u + a ==> s - u < a`) THEN
    MATCH_MP_TAC REAL_LT_LSQRT THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. tr_tensor_bits ((Zs:num->idx->bool) n) / &n`; `t:real`;
                 `tr_tensor_bits (X:idx->bool)`]
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LIM_EVENTUALLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`\n. tr_tensor_bits ((Rs:num->idx->bool) n) / &n -
                      tr_tensor_bits ((Ys:num->idx->bool) n) / &n`;
                 `sqrt(t pow 2 + u pow 2 + &2 * u * c) - u`; `c + ep:real`]
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LIM_EVENTUALLY) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`\n. tr_tensor_bits ((Rs':num->idx->bool) n) / &n -
                      tr_tensor_bits ((Ys:num->idx->bool) n) / &n`;
                 `sqrt(t pow 2 + u pow 2 - &2 * u * c) - u`; `--c + ep:real`]
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LIM_EVENTUALLY) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `eventually (\n:num. 0 < n) sequentially` ASSUME_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN
  EXISTS_TAC
   `\n. (~((Zs:num->idx->bool) n = {}) /\ ~((Ys:num->idx->bool) n = {}) /\
         ~((Rs:num->idx->bool) n = {}) /\ ~((Rs':num->idx->bool) n = {})) /\
        tr_tensor_bits (X:idx->bool) < tr_tensor_bits (Zs n) / &n /\
        tr_tensor_bits (Rs n) / &n - tr_tensor_bits (Ys n) / &n < c + ep /\
        tr_tensor_bits (Rs' n) / &n - tr_tensor_bits (Ys n) / &n < --c + ep /\
        0 < n` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EVENTUALLY_AND]) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AND] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(ixpow (X:idx->bool) n) <= CARD((Zs:num->idx->bool) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_SMT_TAC[TR_TENSOR_CARD_LE_RPOW_BITS;
      TR_BASIC_FINITE_IXPOW; TR_TENSOR_RPOW_BITS; RPOW_MONO_LE; TR_TENSOR_BITS_FUN;
      REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ixpow (X:idx->bool) n`; `(Zs:num->idx->bool) n`]
    CARD_LE_INJ) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW] THEN
  DISCH_THEN(X_CHOOSE_THEN `em:idx->idx` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`(Ys:num->idx->bool) n`; `(Rs:num->idx->bool) n`; `(Rs':num->idx->bool) n`;
    `\i u r. (fls:num->idx->idx->idx->complex) n ((em:idx->idx) i) u r`;
    `\j v r. (frs:num->idx->idx->idx->complex) n ((em:idx->idx) j) v r`;
    `\i v r. (gls:num->idx->idx->idx->complex) n ((em:idx->idx) i) v r`;
    `\j u r. (grs:num->idx->idx->idx->complex) n ((em:idx->idx) j) u r`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:idx`; `j:idx`; `uu:idx`; `vv:idx`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `((em:idx->idx) i = em j <=> i = j) /\
                  (em:idx->idx) i IN (Zs:num->idx->bool) n /\ em j IN Zs n`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`n:num`; `(em:idx->idx) i`; `(em:idx->idx) j`; `uu:idx`; `vv:idx`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x - y < z ==> x <= y + z`) THEN
  ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ; REAL_ARITH `(a - b) / n = a / n - b / n`]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXPOW_APP = prove
 (`!(X:idx->bool) n x i.
        x IN ixpow X n /\ i < n ==> ixapp {i | i < n} x i IN X`,
  SIMP_TAC[ixpow; TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXFUN_IN_IXPOW = prove
 (`!(X:idx->bool) n g.
        ixfun {i | i < n} g IN ixpow X n <=> !i. i < n ==> g i IN X`,
  SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXAPP_IXFUN = prove
 (`!n (g:num->idx) i.
        i < n ==> ixapp {i | i < n} (ixfun {i | i < n} g) i = g i`,
  SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_POWER_LOCAL = prove
 (`!X Z (L:(S)layout) x y n.
        FINITE X /\ FINITE Z
        ==> tr_tensor_layout_local
              (tr_tensor_wire_geometry_log_price_placed (ixpow X n) (ixpow Z n)
                 (tr_tensor_layout_pow L n) x y)
              (tr_tensor_layout_pow
                 (tr_tensor_wire_geometry_log_price_placed X Z L x y) n)
              (\w. ixfun {i | i < n}
                     (\i. ixpair (ixapp {i | i < n} (ixfst w) i)
                            (ixpair (ixapp {i | i < n} (ixfst (ixsnd w)) i)
                                    (ixapp {i | i < n} (ixsnd (ixsnd w)) i)))) /\
            tr_tensor_layout_local
              (tr_tensor_layout_pow
                 (tr_tensor_wire_geometry_log_price_placed X Z L x y) n)
              (tr_tensor_wire_geometry_log_price_placed (ixpow X n) (ixpow Z n)
                 (tr_tensor_layout_pow L n) x y)
              (\v. ixpair (ixfun {i | i < n} (\i. ixfst (ixapp {i | i < n} v i)))
                     (ixpair (ixfun {i | i < n}
                                (\i. ixfst (ixsnd (ixapp {i | i < n} v i))))
                             (ixfun {i | i < n}
                                (\i. ixsnd (ixsnd (ixapp {i | i < n} v i))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; tr_tensor_wire_geometry_log_price_placed;
    TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_BASIC_FINITE_IXPOW; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXFUN_IN_IXPOW;
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT;
    IN_ELIM_THM; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXPOW_APP] THEN
  ASM_MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_TPOW_CONST = prove
 (`!(TT:idx->complex) n w.
        tr_tensor_tpow complex_ring TT n (ixfun {i:num | i < n} (\i. w)) =
        TT w pow n`,
  SIMP_TAC[tr_tensor_tpow; CONJUNCT2 TR_TENSOR_TPI_APPLY; FINITE_NUMSEG_LT;
           RING_PRODUCT_CONST; COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW;
           CARD_NUMSEG_LT]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_POWER_LANDSCAPE = prove
 (`!(A:S->bool) val d pen f X Z L TT k B n.
        tr_tensor_wire_geometry_log_price A val d pen /\
        FINITE X /\ FINITE Z /\ tr_tensor_layout_supp L SUBSET A /\
        (?w. w IN ixprod X (ixprod Z (tr_tensor_layout_fmt L)) /\
             ~(TT w = Cx(&0))) /\
        (!x y. x IN A /\ y IN A
               ==> val (tr_tensor_wire_geometry_log_price_placed X Z L x y) TT =
                   k * f x y + B)
        ==> ?UU. (?w. w IN ixprod (ixpow X n)
                             (ixprod (ixpow Z n)
                                (tr_tensor_layout_fmt (tr_tensor_layout_pow L n))) /\
                      ~(UU w = Cx(&0))) /\
                 (!x y. x IN A /\ y IN A
                        ==> val (tr_tensor_wire_geometry_log_price_placed
                                   (ixpow X n) (ixpow Z n)
                                   (tr_tensor_layout_pow L n) x y) UU =
                            (&n * k) * f x y + &n * B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `e = \w. ixfun {i:num | i < n}
             (\i. ixpair (ixapp {i:num | i < n} (ixfst w) i)
                    (ixpair (ixapp {i:num | i < n} (ixfst (ixsnd w)) i)
                            (ixapp {i:num | i < n} (ixsnd (ixsnd w)) i)))` THEN
  ABBREV_TAC
   `e' = \v. ixpair (ixfun {i:num | i < n} (\i. ixfst (ixapp {i:num | i < n} v i)))
              (ixpair (ixfun {i:num | i < n}
                         (\i. ixfst (ixsnd (ixapp {i:num | i < n} v i))))
                      (ixfun {i:num | i < n}
                         (\i. ixsnd (ixsnd (ixapp {i:num | i < n} v i)))))` THEN
  SUBGOAL_THEN
   `!v. v IN ixpow (ixprod X (ixprod Z (tr_tensor_layout_fmt (L:(S)layout)))) n
        ==> (e:idx->idx) ((e':idx->idx) v) = v`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e"; "e'"] THEN
    SIMP_TAC[ixpow; TR_BASIC_FORALL_IN_IXPI; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT;
      IN_ELIM_THM; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXAPP_IXFUN] THEN
    ASM_MESON_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  EXISTS_TAC `\w. tr_tensor_tpow complex_ring (TT:idx->complex) n ((e:idx->idx) w)` THEN
  SUBGOAL_THEN
   `!x y. tr_tensor_wire_geometry_log_price_nz
            (tr_tensor_wire_geometry_log_price_placed (ixpow X n) (ixpow Z n)
               (tr_tensor_layout_pow (L:(S)layout) n) x y)
            (\w. tr_tensor_tpow complex_ring (TT:idx->complex) n ((e:idx->idx) w)) /\
          (x IN A /\ y IN A
           ==> val (tr_tensor_wire_geometry_log_price_placed (ixpow X n) (ixpow Z n)
                      (tr_tensor_layout_pow L n) x y)
                   (\w. tr_tensor_tpow complex_ring TT n (e w)) =
               (&n * k) * f x y + &n * B)`
  MP_TAC THENL
   [ALL_TAC;
    ASM_MESON_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NZ_PLACED; TR_BASIC_FINITE_IXPOW]] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_POWER_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`A:S->bool`; `val:(S)layout->(idx->complex)->real`; `d:S->S->real`; `pen:real`;
    `tr_tensor_layout_pow
       (tr_tensor_wire_geometry_log_price_placed X Z (L:(S)layout) x y) n`;
    `tr_tensor_tpow complex_ring (TT:idx->complex) n`;
    `tr_tensor_wire_geometry_log_price_placed (ixpow X n) (ixpow Z n)
       (tr_tensor_layout_pow (L:(S)layout) n) x y`; `e:idx->idx`; `e':idx->idx`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_EQUIV_PULL) THEN
  ASM_SIMP_TAC[tr_tensor_wire_geometry_log_price_nz; TR_TENSOR_LAYOUT_REL_POW;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED; TR_BASIC_FINITE_IXPOW] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `ixfun {i:num | i < n} (\i. (w:idx))` THEN
    ASM_REWRITE_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_IXFUN_IN_IXPOW;
                    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_TPOW_CONST; COMPLEX_POW_EQ_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED; TR_BASIC_FINITE_IXPOW;
    TR_TENSOR_LAYOUT_SUPP_POW; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_FIELDS;
    tr_tensor_wire_geometry_log_price_nz]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SPLIT = prove
 (`!(A:S->bool) val d pen f a b x0 y0 c ep.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_wire_geometry_log_price_landscape A val f /\
        a IN A /\ b IN A /\ x0 IN A /\ y0 IN A /\ &0 < ep
        ==> tr_tensor_wire_geometry_log_price_split_goal A val d f a b x0 y0 c ep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_wire_geometry_log_price_landscape]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:idx->bool`; `Z:idx->bool`; `L:(S)layout`;
                       `TT:idx->complex`; `k:real`; `B:real`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_CASES_TAC `(d:S->S->real) a b = &0` THENL
   [REWRITE_TAC[tr_tensor_wire_geometry_log_price_split_goal] THEN
    EXISTS_TAC `f:S->S->real` THEN
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
     [`f:S->S->real`; `X:idx->bool`; `Z:idx->bool`; `L:(S)layout`; `TT:idx->complex`;
      `k:real`; `B:real`]
     TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NULL_PULL THEN
    ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_COMM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (d:S->S->real) a b` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `~(X:idx->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXPROD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`X:idx->bool`; `k / (d:S->S->real) a b * c`;
                 `k / (d:S->S->real) a b * ep`]
         TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_UNBALANCED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `eventually (\n. &1 <= &n /\ pen <= (&n * k) * ep) sequentially`
  MP_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(SPEC `pen / (k * ep)` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= &n /\ &N <= &n` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `pen / (k * ep) <= &n` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND; EVENTUALLY_SEQUENTIALLY] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o SPEC `n:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`f:S->S->real`; `X:idx->bool`; `Z:idx->bool`; `L:(S)layout`; `TT:idx->complex`; `k:real`;
    `B:real`; `n:num`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_POWER_LANDSCAPE THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `UU:idx->complex` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `tr_tensor_layout_supp (tr_tensor_layout_pow (L:(S)layout) n) SUBSET A`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n * k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(tr_tensor_bits (R:idx->bool) - tr_tensor_bits (Y:idx->bool)) *
    (d:S->S->real) a b <= (&n * k) * (c + ep) /\
    (tr_tensor_bits (R':idx->bool) - tr_tensor_bits (Y:idx->bool)) *
    (d:S->S->real) a b <= (&n * k) * (--c + ep)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `((k / d a b * c + k / d a b * ep) * &n) * (d:S->S->real) a b`;
      EXISTS_TAC `((--(k / d a b * c) + k / d a b * ep) * &n) *
                  (d:S->S->real) a b`] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
       MATCH_MP_TAC REAL_EQ_IMP_LE THEN
       UNDISCH_TAC `~((d:S->S->real) a b = &0)` THEN CONV_TAC REAL_FIELD]);
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SPLIT_FINITE THEN
  MAP_EVERY EXISTS_TAC [`pen:real`; `ixpow X n`; `ixpow Z n`;
    `tr_tensor_layout_pow (L:(S)layout) n`; `UU:idx->complex`; `&n * k`; `&n * B`; `Y:idx->bool`;
    `R:idx->bool`; `R':idx->bool`; `fl:idx->idx->idx->complex`; `fr:idx->idx->idx->complex`;
    `gl:idx->idx->idx->complex`; `gr:idx->idx->idx->complex`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BETWEEN_SWAP = prove
 (`!(A:S->bool) val d pen a b z t.
        tr_tensor_wire_geometry_log_price A val d pen /\
        a IN A /\ b IN A /\ z IN A /\
        tr_tensor_wire_geometry_between d a b z t
        ==> tr_tensor_wire_geometry_between d b a z (&1 - t)`,
  ASM_SMT_TAC[tr_tensor_wire_geometry_between; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_COMM]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_SINGLE = prove
 (`!(A:S->bool) val d pen f a b z t y.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_wire_geometry_log_price_landscape A val f /\
        a IN A /\ b IN A /\ z IN A /\ y IN A /\ &0 <= t /\ t <= &1 /\
        tr_tensor_wire_geometry_between d a b z t
        ==> f z y <= (&1 - t) * f a y + t * f b y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(r < l) ==> l <= r`) THEN DISCH_TAC THEN
  ABBREV_TAC `ep = ((f:S->S->real) z y - ((&1 - t) * f a y + t * f b y)) / &4` THEN
  SUBGOAL_THEN `&0 < ep` ASSUME_TAC THENL
   [EXPAND_TAC "ep" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`f:S->S->real`; `a:S`; `b:S`; `z:S`; `y:S`; `(f:S->S->real) a y - f b y`; `ep:real`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SPLIT THEN
  ASM_REWRITE_TAC[tr_tensor_wire_geometry_log_price_split_goal;
                  tr_tensor_wire_geometry_log_price_pull_to] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:S->S->real`
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  STRIP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:S`; `&1 - t`; `y:S`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_BETWEEN_SWAP]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (&1 - t) * ep` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PULL_START_STOP = prove
 (`!(A:S->bool) val d pen f g a b c.
        tr_tensor_wire_geometry_log_price A val d pen /\ a IN A /\ b IN A /\
        tr_tensor_wire_geometry_log_price_pull_to A d a b f g c
        ==> !y. y IN A
                ==> g a y <= f a y /\ g a y <= f b y + c /\ g b y <= f b y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_wire_geometry_log_price_pull_to] THEN
  STRIP_TAC THEN X_GEN_TAC `y:S` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:S`; `&0`; `y:S`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:S`; `&1`; `y:S`]) THEN
  ASM_SMT_TAC[tr_tensor_wire_geometry_between; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SELF]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_COUPLE = prove
 (`!(A:S->bool) val d pen f a b z a' b' z' ep.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_wire_geometry_log_price_landscape A val f /\
        a IN A /\ b IN A /\ z IN A /\ a' IN A /\ b' IN A /\ z' IN A /\ &0 < ep
        ==> ?g. tr_tensor_wire_geometry_log_price_landscape A val g /\
                f z z' <= g z z' + ep /\
                g a a' <= f a a' /\ g b b' <= f b b' /\
                g a b' + g b a' <=
                (f a a' + f b b' + f a b' + f b a') / &2 + ep`,
  REPEAT STRIP_TAC THEN
  TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
   [`f:S->S->real`; `a:S`; `b:S`; `z:S`; `z':S`;
    `((f:S->S->real) a a' - f b a' + f a b' - f b b') / &2`; `ep:real`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SPLIT THEN
  ASM_REWRITE_TAC[tr_tensor_wire_geometry_log_price_split_goal] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PULL_START_STOP]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_SWAP = prove
 (`!(A:S->bool) val d pen f.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_wire_geometry_log_price_landscape A val f
        ==> tr_tensor_wire_geometry_log_price_landscape A val (\y x. f x y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_log_price_landscape] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:idx->bool`; `Z:idx->bool`; `L:(S)layout`;
                       `TT:idx->complex`; `k:real`; `B:real`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`Z:idx->bool`; `X:idx->bool`; `L:(S)layout`;
    `\v. (TT:idx->complex)
           (ixpair (ixfst (ixsnd v)) (ixpair (ixfst v) (ixsnd (ixsnd v))))`;
    `k:real`; `B:real`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`A:S->bool`; `val:(S)layout->(idx->complex)->real`; `d:S->S->real`; `pen:real`;
    `tr_tensor_wire_geometry_log_price_placed X Z (L:(S)layout) y x`; `TT:idx->complex`;
    `tr_tensor_wire_geometry_log_price_placed Z X (L:(S)layout) x y`;
    `\v:idx. ixpair (ixfst (ixsnd v)) (ixpair (ixfst v) (ixsnd (ixsnd v)))`;
    `\v:idx. ixpair (ixfst (ixsnd v)) (ixpair (ixfst v) (ixsnd (ixsnd v)))`]
   TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_EQUIV_PULL) THEN
  ASM_SIMP_TAC[tr_tensor_wire_geometry_log_price_nz;
               TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_PLACED] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[tr_tensor_wire_geometry_log_price_placed; IMP_CONJ;
                RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    REPEAT CONJ_TAC THENL
     [TR_TENSOR_LAYOUT_LOCAL_TAC; TR_TENSOR_LAYOUT_LOCAL_TAC;
        ASM_MESON_TAC[]];
    SIMP_TAC[]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LE_EPS = prove
 (`!x y. (!e. &0 < e ==> x <= y + e) ==> x <= y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH `~(y < x) ==> x <= y`) THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `(x - y) / &2`) THEN
  ASM_REAL_ARITH_TAC);;

let TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_JOINT = prove
 (`!(A:S->bool) val d pen f a b z a' b' z' t.
        tr_tensor_wire_geometry_log_price A val d pen /\
        tr_tensor_wire_geometry_log_price_landscape A val f /\
        a IN A /\ b IN A /\ z IN A /\ a' IN A /\ b' IN A /\ z' IN A /\
        &0 <= t /\ t <= &1 /\
        tr_tensor_wire_geometry_between d a b z t /\
        tr_tensor_wire_geometry_between d a' b' z' t
        ==> f z z' <= (&1 - t) * f a a' + t * f b b'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (&1 - t) * t /\ (&1 - t) * t <= &1 - t /\ (&1 - t) * t <= t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (g:S->S->real).
      tr_tensor_wire_geometry_log_price_landscape A val g
      ==> g z z' <= (&1 - t - (&1 - t) * t * (&1 / &2) pow n) * g a a' +
                    (t - (&1 - t) * t * (&1 / &2) pow n) * g b b' +
                    ((&1 - t) * t * (&1 / &2) pow n) * (g a b' + g b a')`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [X_GEN_TAC `g:S->S->real` THEN DISCH_TAC THEN
      TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC [`g:S->S->real`]
        TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_SWAP THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
       [`g:S->S->real`; `a:S`; `b:S`; `z:S`; `t:real`; `z':S`]
       TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_SINGLE THEN
      TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
       [`\y x. (g:S->S->real) x y`; `a':S`; `b':S`; `z':S`; `t:real`; `a:S`]
       TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_SINGLE THEN
      TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
       [`\y x. (g:S->S->real) x y`; `a':S`; `b':S`; `z':S`; `t:real`; `b:S`]
       TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_SINGLE THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       `(&1 - t) * (g:S->S->real) a z' <=
        (&1 - t) * ((&1 - t) * g a a' + t * g a b') /\
        t * (g:S->S->real) b z' <= t * ((&1 - t) * g b a' + t * g b b')`
      MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `g:S->S->real` THEN DISCH_TAC THEN
    ABBREV_TAC `u = (&1 - t) * t * (&1 / &2) pow n` THEN
    SUBGOAL_THEN `(&1 - t) * t * (&1 / &2) pow (SUC n) = u / &2` SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= u /\ u <= (&1 - t) * t` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      SUBGOAL_THEN `&0 <= (&1 / &2) pow n /\ (&1 / &2) pow n <= &1` MP_TAC THENL
       [ASM_SMT_TAC[REAL_POW_LE; REAL_POW_1_LE]; ALL_TAC] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_MUL];
        REWRITE_TAC[REAL_MUL_ASSOC] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LE_EPS THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_USE_TAC
     [`g:S->S->real`; `a:S`; `b:S`; `z:S`; `a':S`; `b':S`; `z':S`; `e / &2`]
     TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_COUPLE THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:S->S->real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:S->S->real`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(&1 - t - u) * (h:S->S->real) a a' <= (&1 - t - u) * g a a' /\
      (t - u) * (h:S->S->real) b b' <= (t - u) * g b b' /\
      u * ((h:S->S->real) a b' + h b a') <=
      u * ((g a a' + g b b' + g a b' + g b a') / &2 + e / &2) /\
      &0 <= (&1 - u) * e`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(r < l) ==> l <= r`) THEN DISCH_TAC THEN
  ABBREV_TAC `M = (&1 - t) * t * ((f:S->S->real) a b' + f b a' - f a a' - f b b')` THEN
  ABBREV_TAC `D = (f:S->S->real) z z' - ((&1 - t) * f a a' + t * f b b')` THEN
  ASM_CASES_TAC `&0 < M` THENL
   [MP_TAC(SPECL [`&1 / &2`; `D / M`] REAL_ARCH_POW_INV) THEN
    ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The wire laws.                                                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP = prove
 (`!A val d pen.
      FINITE A /\ ~(A = {}) /\
      tr_tensor_wire_geometry_log_price A val (d:S->S->real) pen
      ==> tr_tensor_wire_geometry_wire_laws A d`,
  REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo] THEN
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_SELF; TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_COMM;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_TRIANGLE;
              tr_tensor_wire_geometry_log_price_cost;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_CROSSING;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_JOINT;
              TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LANDSCAPE_D]);;
