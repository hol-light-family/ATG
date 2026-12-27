(* ========================================================================= *)
(* Asymptotic order from price comparisons after arbitrary site maps. A      *)
(* price comparison finances a lower target by an upper budget at            *)
(* arbitrarily negative mass, through extended weighted prices and a menu on *)
(* a larger site set; finance of menus; crude finance                        *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_CRUDE); powers, credit and spectators          *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_POW, _FINANCE_CREDIT,                  *)
(* _FINANCE_SPECTATOR); buying from a financed menu (_FINANCE_BUY); and the  *)
(* transaction criterion (_FINANCE_TX).                                      *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_price_comparison (:T) k s0 lo hi              *)
(*                    the price comparison: lower target lo, upper budget hi *)
(*   tr_schanuel_tensor_height_finance (:T) k s0 D Y                         *)
(*                    finance of the menus D, Y                              *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_height_uniform_bounds.ml; menus and   *)
(* pay of Tensor/tr_schanuel_tensor_price_menu.ml).                          *)
(* - tr_schanuel_tensor_height_price_comparison has a phantom type (:T) for  *)
(*   the HOL type of the extended sites (with an injective i:S->T), and a    *)
(*   site set s0 of S: the pullback of the extended price pr p along i       *)
(*   agrees with p on the objects supported in s0. The weighted prices are   *)
(*   indexed by the set of prices on S; the menu U is in                     *)
(*   tr_schanuel_tensor_price_menu k; q ranges over the prices on T.         *)
(*   tr_schanuel_tensor_height_finance (:T) k s0 D Y is the comparison of    *)
(*   the pay functions of D and Y (the theorems take D, Y in                 *)
(*   tr_schanuel_tensor_price_menu_on k s0).                                 *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_CRUDE: the bound a is for the types T, I of   *)
(*   the theorem (all index sets of I, all site maps S->T), as in            *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_CRUDE.                            *)
(* - The image of a menu d under a site map i is                             *)
(*   IMAGE (tr_schanuel_tensor_price_obj_map k i) d; powers and products of  *)
(*   menus are tr_schanuel_tensor_price_set_pow and                          *)
(*   tr_schanuel_tensor_price_set_mul (menus are sets, as in                 *)
(*   Tensor/tr_schanuel_tensor_price_menu.ml).                               *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_BUY has no hypothesis for the price   *)
(*   laws: its proof cites TR_SCHANUEL_TENSOR_HEIGHT_ENGINE and              *)
(*   TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES. The menus are supported in the  *)
(*   site set s0, as is the target z.                                        *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_TX: the targets of the site maps are  *)
(*   in the type idx, as in tr_schanuel_tensor_price_asymptotic_order of     *)
(*   Tensor/tr_schanuel_tensor_price_basic.ml: finite nonempty site sets t   *)
(*   of idx and f mapping S into t; the finance at each such t uses the      *)
(*   phantom type (:T) of the theorem.                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_uniform_bounds.ml";;
needs "Tensor/tr_schanuel_tensor_price_menu.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_schanuel_tensor_height_price_comparison = new_definition
 `tr_schanuel_tensor_height_price_comparison (tty:T->bool) (k:A ring)
     (s0:S->bool) (lo:((S)layout#(idx->A)->real)->real)
     (hi:((S)layout#(idx->A)->real)->real) <=>
    !a. ?J. 0 < J /\
            ?(i:S->T) (pr:((S)layout#(idx->A)->real)->(T)layout#(idx->A)->real)
             (sl:((S)layout#(idx->A)->real)->real).
               (!u w. i u = i w ==> u = w) /\
               tr_schanuel_tensor_height_weighted_prices k
                 (tr_schanuel_tensor_price_price k) pr sl /\
               (!p y. tr_schanuel_tensor_price_is_price k p /\
                      y IN tr_schanuel_tensor_price_obj k /\
                      tr_schanuel_tensor_price_obj_supp k y SUBSET s0
                      ==> tr_schanuel_tensor_price_price_pull k (pr p) i y = p y) /\
               ?U. U IN tr_schanuel_tensor_price_menu k /\
                   tr_schanuel_tensor_height_uniform_bound k
                     (tr_schanuel_tensor_price_price k) pr sl U
                     (&J * a) (\p. &J * hi p) /\
                   (!q. tr_schanuel_tensor_price_is_price k q
                        ==> &J * lo (tr_schanuel_tensor_price_price_pull k q i) <=
                            tr_schanuel_tensor_price_price_pay q U)`;;

let tr_schanuel_tensor_height_finance = new_definition
 `tr_schanuel_tensor_height_finance (tty:T->bool) (k:A ring) (s0:S->bool)
     (D:(S)layout#(idx->A)->bool) (Y:(S)layout#(idx->A)->bool) <=>
    tr_schanuel_tensor_height_price_comparison tty k s0
      (\p. tr_schanuel_tensor_price_price_pay p D)
      (\p. tr_schanuel_tensor_price_price_pay p Y)`;;

let TR_SCHANUEL_TENSOR_HEIGHT_CRUDE = prove
 (`!(k:A ring) (d:(S)layout#(idx->A)->bool).
        number_field k /\ d IN tr_schanuel_tensor_price_menu k
        ==> ?a. !(Is:I->bool) (pr:I->(T)layout#(idx->A)->real) sl (i:S->T).
                  tr_schanuel_tensor_height_weighted_prices k Is pr sl
                  ==> tr_schanuel_tensor_height_uniform_bound k Is pr sl
                        (IMAGE (tr_schanuel_tensor_price_obj_map k i) d) a
                        (\p. tr_schanuel_tensor_price_price_pay
                               (tr_schanuel_tensor_price_price_pull k (pr p) i) d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:(S)layout#(idx->A). ?a. x IN d ==>
       !(Is:I->bool) (pr:I->(T)layout#(idx->A)->real) sl (i:S->T).
          tr_schanuel_tensor_height_weighted_prices k Is pr sl
          ==> tr_schanuel_tensor_height_power_bound k Is pr sl
                (tr_schanuel_tensor_price_obj_map k i x) a
                (\p. pr p (tr_schanuel_tensor_price_obj_map k i x))`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_CRUDE;
     TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `A0:(S)layout#(idx->A)->real` (LABEL_TAC "A0"))] THEN
  MP_TAC(ISPEC `IMAGE (A0:(S)layout#(idx->A)->real) d` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
    TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE; TR_SCHANUEL_TENSOR_PRICE_MENU_NONEMPTY] THEN
  STRIP_TAC THEN
  EXISTS_TAC `sup (IMAGE (A0:(S)layout#(idx->A)->real) d)` THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_uniform_bound; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MONO THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_LE_PAY; TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET]);;

(* Opens a price comparison: witnesses J, i, pr, sl, U; labels "ext", "low". *)
let TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_OPEN_TAC =
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `J:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:S->T` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `pr:((S)layout#(idx->A)->real)->(T)layout#(idx->A)->real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sl:((S)layout#(idx->A)->real)->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ext")
      (X_CHOOSE_THEN `U:(T)layout#(idx->A)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))))))) THEN
  ASM_REWRITE_TAC[];;

let TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_POW = prove
 (`!(k:A ring) (s0:S->bool) D Y n.
        number_field k /\
        D IN tr_schanuel_tensor_price_menu_on k s0 /\
        Y IN tr_schanuel_tensor_price_menu_on k s0 /\
        tr_schanuel_tensor_height_finance (:T) k s0 D Y /\ 0 < n
        ==> tr_schanuel_tensor_height_finance (:T) k s0
              (tr_schanuel_tensor_price_set_pow k D n)
              (tr_schanuel_tensor_price_set_pow k Y n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_finance;
              tr_schanuel_tensor_height_price_comparison] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fin") ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  X_GEN_TAC `a:real` THEN
  USE_THEN "fin" (MP_TAC o SPEC `a / &n`) THEN
  TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_OPEN_TAC THEN
  EXISTS_TAC `tr_schanuel_tensor_price_set_pow k (U:(T)layout#(idx->A)->bool) n` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_POW] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`&n * (&J * a / &n)`;
      `\p:(S)layout#(idx->A)->real.
          &n * (&J * tr_schanuel_tensor_price_price_pay p Y)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_POW THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MATCH_MP_TAC(REAL_FIELD `~(n = &0) ==> n * (j * a / n) = j * a`) THEN
      REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
        TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_POW; TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS]];
    X_GEN_TAC `q:(T)layout#(idx->A)->real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_POW;
                 TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
                   TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS] THEN
    USE_THEN "low" (MP_TAC o C MATCH_MP
      (ASSUME `tr_schanuel_tensor_price_is_price k (q:(T)layout#(idx->A)->real)`)) THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `n * (j * x) <= n * y ==> j * (n * x) <= n * y:real`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_CONGR_LEMMA = prove
 (`!(k:A ring) (s0:S->bool) lo hi lo' hi'.
        tr_schanuel_tensor_height_price_comparison (:T) k s0 lo hi /\
        (!p. tr_schanuel_tensor_price_is_price k p
             ==> lo' p = lo p /\ hi' p = hi p)
        ==> tr_schanuel_tensor_height_price_comparison (:T) k s0 lo' hi'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_price_comparison] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h") (LABEL_TAC "eq")) THEN
  X_GEN_TAC `a:real` THEN USE_THEN "h" (MP_TAC o SPEC `a:real`) THEN
  TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_OPEN_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_MONO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL]);;

let TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_CREDIT = prove
 (`!(k:A ring) (s0:S->bool) D Y s.
        number_field k /\
        D IN tr_schanuel_tensor_price_menu_on k s0 /\
        Y IN tr_schanuel_tensor_price_menu_on k s0 /\
        s IN tr_schanuel_tensor_price_menu_on k s0 /\
        tr_schanuel_tensor_height_price_comparison (:T) k s0
          (\p. tr_schanuel_tensor_price_price_pay p D -
               tr_schanuel_tensor_price_price_pay p s)
          (\p. tr_schanuel_tensor_price_price_pay p Y -
               tr_schanuel_tensor_price_price_pay p s)
        ==> tr_schanuel_tensor_height_finance (:T) k s0 D Y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_finance;
              tr_schanuel_tensor_height_price_comparison] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  SUBGOAL_THEN
   `(D:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k /\
    (Y:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k /\
    (s:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(S)layout#(idx->A)->bool`]
    (INST_TYPE [`:(S)layout#(idx->A)->real`,`:I`] TR_SCHANUEL_TENSOR_HEIGHT_CRUDE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (LABEL_TAC "crude")) THEN
  X_GEN_TAC `a:real` THEN USE_THEN "h" (MP_TAC o SPEC `a - b:real`) THEN
  TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_OPEN_TAC THEN
  ABBREV_TAC `Si = IMAGE (tr_schanuel_tensor_price_obj_map k (i:S->T))
                     (s:(S)layout#(idx->A)->bool)` THEN
  SUBGOAL_THEN `(Si:(T)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_MAP];
    ALL_TAC] THEN
  EXISTS_TAC `tr_schanuel_tensor_price_set_mul k
                (tr_schanuel_tensor_price_set_pow k (Si:(T)layout#(idx->A)->bool) J)
                (U:(T)layout#(idx->A)->bool)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_MUL;
               TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_POW] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`&J * b + &J * (a - b)`;
      `\p:(S)layout#(idx->A)->real.
          &J * tr_schanuel_tensor_price_price_pay
                 (tr_schanuel_tensor_price_price_pull (k:A ring)
                    ((pr:((S)layout#(idx->A)->real)->(T)layout#(idx->A)->real) p)
                    (i:S->T)) (s:(S)layout#(idx->A)->bool) +
          &J * (tr_schanuel_tensor_price_price_pay p Y -
                tr_schanuel_tensor_price_price_pay p s)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_MUL THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
                   TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_POW THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET];
      REAL_ARITH_TAC;
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
        TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_AGREE_PAY_LEMMA]];
    X_GEN_TAC `q:(T)layout#(idx->A)->real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL;
                 TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_POW;
                 TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_POW] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_PULL]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_SPECTATOR = prove
 (`!(k:A ring) (s0:S->bool) D Y s.
        number_field k /\
        D IN tr_schanuel_tensor_price_menu_on k s0 /\
        Y IN tr_schanuel_tensor_price_menu_on k s0 /\
        s IN tr_schanuel_tensor_price_menu_on k s0 /\
        tr_schanuel_tensor_height_finance (:T) k s0 D Y
        ==> tr_schanuel_tensor_height_finance (:T) k s0
              (tr_schanuel_tensor_price_set_mul k s D)
              (tr_schanuel_tensor_price_set_mul k s Y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_CREDIT THEN
  EXISTS_TAC `s:(S)layout#(idx->A)->bool` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_MUL; TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS;
    TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_CONGR_LEMMA; tr_schanuel_tensor_height_finance;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL]);;

let TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_BUY = prove
 (`!(k:A ring) (s0:S->bool) D Y x z.
        number_field k /\
        D IN tr_schanuel_tensor_price_menu_on k s0 /\
        Y IN tr_schanuel_tensor_price_menu_on k s0 /\
        tr_schanuel_tensor_height_finance (:T) k s0 D Y /\ x IN D /\
        z IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k z SUBSET s0 /\
        tr_schanuel_tensor_price_obj_res k x z
        ==> tr_schanuel_tensor_price_asymptotic_span k z Y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_finance;
              tr_schanuel_tensor_height_price_comparison] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fin")
      STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  SUBGOAL_THEN
   `(D:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k /\
    (Y:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_ENGINE THEN MAP_EVERY EXISTS_TAC [`s0:S->bool`;
    `\p:(S)layout#(idx->A)->real. tr_schanuel_tensor_price_price_pay p Y`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET; TR_SCHANUEL_TENSOR_PRICE_MENU_LIVE;
               TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE_POW;
               TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:(S)layout#(idx->A)->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                   `Y:(S)layout#(idx->A)->bool`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ACHIEVE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `a:real` THEN USE_THEN "fin" (MP_TAC o SPEC `a:real`) THEN
  TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_OPEN_TAC THEN
  EXISTS_TAC `U:(T)layout#(idx->A)->bool` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_MENU_LIVE;
               TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN] THEN
  X_GEN_TAC `q:(T)layout#(idx->A)->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(T)layout#(idx->A)->real`;
                 `U:(T)layout#(idx->A)->bool`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ACHIEVE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:(T)layout#(idx->A)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS `&J * tr_schanuel_tensor_price_price_pay
    (tr_schanuel_tensor_price_price_pull k (q:(T)layout#(idx->A)->real) (i:S->T)) D` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "low" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS;
    GSYM TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
  TRANS_TAC REAL_LE_TRANS `tr_schanuel_tensor_price_price_pull k (q:(T)layout#(idx->A)->real)
    (i:S->T) (x:(S)layout#(idx->A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_RES THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_LE_PAY]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_IMAGE_ON_LEMMA = prove
 (`!(k:A ring) (t:idx->bool) (f:S->idx) (D:(S)layout#(idx->A)->bool).
        D IN tr_schanuel_tensor_price_menu k /\ (!a. f a IN t)
        ==> IMAGE (tr_schanuel_tensor_price_obj_map k f) D IN
            tr_schanuel_tensor_price_menu_on k t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_menu_on; IN_ELIM_THM;
    TR_SCHANUEL_TENSOR_PRICE_MENU_MAP; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:(S)layout#(idx->A)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN ASM SET_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_TX = prove
 (`!(k:A ring) (D:(S)layout#(idx->A)->bool) Y.
        number_field k /\
        D IN tr_schanuel_tensor_price_menu k /\
        Y IN tr_schanuel_tensor_price_menu k /\
        (!(t:idx->bool) (f:S->idx).
            FINITE t /\ ~(t = {}) /\ (!a. f a IN t)
            ==> tr_schanuel_tensor_height_finance (:T) k t
                  (IMAGE (tr_schanuel_tensor_price_obj_map k f) D)
                  (IMAGE (tr_schanuel_tensor_price_obj_map k f) Y))
        ==> tr_schanuel_tensor_price_asymptotic_order k D Y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_order] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ABBREV_TAC `D' = IMAGE (tr_schanuel_tensor_price_obj_map k (f:S->idx))
                     (D:(S)layout#(idx->A)->bool)` THEN
  ABBREV_TAC `Y' = IMAGE (tr_schanuel_tensor_price_obj_map k (f:S->idx))
                     (Y:(S)layout#(idx->A)->bool)` THEN
  SUBGOAL_THEN `(x:(idx)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
      TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS;
        TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_IMAGE_ON_LEMMA]; ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [UNDISCH_TAC `(x:(idx)layout#(idx->A)) IN
                 tr_schanuel_tensor_price_set_pow k D' m` THEN
    ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow; IN_SING] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_RES THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET; SING_SUBSET];
      EXISTS_TAC `tr_schanuel_tensor_price_obj_mul k (s:(idx)layout#(idx->A))
                    (tr_schanuel_tensor_price_obj_one k)` THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; IN_SING] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `z = tr_schanuel_tensor_price_obj_zero (k:A ring):(idx)layout#(idx->A)` THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_ZERO]; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_BUY THEN
  MAP_EVERY EXISTS_TAC
   [`t:idx->bool`;
    `tr_schanuel_tensor_price_set_mul k {s:(idx)layout#(idx->A)}
       (tr_schanuel_tensor_price_set_pow k D' m)`;
    `tr_schanuel_tensor_price_obj_mul k (s:(idx)layout#(idx->A)) x`] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_MUL; TR_SCHANUEL_TENSOR_PRICE_MENU_POW;
    TR_SCHANUEL_TENSOR_PRICE_MENU_MUL_MEM; TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_SPECTATOR;
      TR_SCHANUEL_TENSOR_HEIGHT_FINANCE_POW; TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO;
          TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_IMAGE_ON_LEMMA]);;
