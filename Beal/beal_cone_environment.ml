(* ========================================================================= *)
(* Explicit product presentations (rows), environments (independent          *)
(* variables tagged with sectors, given by the relations of agreement on all *)
(* variables tagged inside a sector), atoms, products, typed functions,      *)
(* local maps, isomorphisms.                                                 *)
(*                                                                           *)
(*   :beal_rows, beal_cone_rows R      rows and their validity               *)
(*   beal_cone_rows_carrier R, _index R, _alpha R, _tag R, _equiv R          *)
(*                                     the components of rows (see Encoding) *)
(*   beal_cone_rows_rel R si x y       x, y agree on all variables tagged    *)
(*                                     inside si                             *)
(*   beal_cone_rows_env R, _atom si X, _prod R S, _pi K R                    *)
(*   :beal_env                         the environments, on all carriers at  *)
(*                                     once                                  *)
(*   beal_cone_env_carrier A           the carrier of A                      *)
(*   beal_cone_env_rel A si x y        the relation of A at the sector si    *)
(*   beal_cone_env_rows A              rows that present A (a choice)        *)
(*   beal_cone_env_atom si X, _prod A B, _pi K A                             *)
(*   beal_cone_env_typed A si f        the sector si types f                 *)
(*   beal_cone_env_local A B f         f is a local map from A to B          *)
(*   beal_cone_env_is_iso A B e        e is an isomorphism from A to B       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_basic.ml,                              *)
(* Tensor/rh_price_view_defs.ml).                                            *)
(* - Assignment types X are sets of idx (the universal index type); their    *)
(*   products, products over finite index sets, sums, sums over index sets   *)
(*   and the one-point type are the codes ixprod, ixpi, ixsum, ixsigma,      *)
(*   ixunit.                                                                 *)
(* - Rows are a tuple R = (X,J,al,tag,e) : beal_rows with the validity       *)
(*   predicate beal_cone_rows: J a finite set of idx (the indices of the     *)
(*   variables), al i the set of the values of the variable i, tag i its     *)
(*   sector, e a bijection from X onto ixpi J al (the variable i of x is     *)
(*   ixapp J (e x) i).                                                       *)
(* - The environments are the new type beal_env, as the views of             *)
(*   Tensor/rh_price_view_defs.ml: its elements are the pairs (X,r) with r   *)
(*   the relation of some valid rows on X, normalized to X (r si x y implies *)
(*   that x and y are in X). So environments on all assignment types are     *)
(*   one HOL type, an environment knows its carrier, environments are equal  *)
(*   iff their relations are (BEAL_CONE_ENV_EXT), and no theorem needs a     *)
(*   validity hypothesis. That A is an environment on X is                   *)
(*   beal_cone_env_carrier A = X where X is needed.                          *)
(* - Functions on assignments are functions on idx whose values on the       *)
(*   carrier matter; a bijection from X onto Y is a function e with          *)
(*   BIJ e X Y.                                                              *)
(* - In beal_cone_rows_pi and beal_cone_env_pi the index set K is a finite   *)
(*   set of idx (the index set ixsigma of beal_cone_rows_pi needs codes).    *)
(* - Sector variables are si, sj, sk (I is the identity constant of HOL).    *)
(* - The theorems on the relations state membership in the carrier.          *)
(* Inputs: Tensor/tr_basic.ml (the index type idx and its codes) through     *)
(* Beal/beal_prelude.ml; Beal/beal_cone_sector.ml.                           *)
(* The proofs: every law of an environment is read off some valid rows       *)
(* presenting it (BEAL_CONE_ENVIRONMENT_REL_ROWS), and the constructions     *)
(* atom, prod, pi are valid because the corresponding rows are. The          *)
(* bijections between the codes that this needs are proved here:             *)
(* BEAL_CONE_ENVIRONMENT_IXPI_UNIT, _PROD_BIJ, _PI_BIJ.                      *)
(* Auxiliary lemmas (prefix BEAL_CONE_ENVIRONMENT_):                         *)
(*   _REL_ROWS       every environment has valid rows with its carrier and   *)
(*                   its relation                                            *)
(*   _CARRIER        x IN beal_cone_env_carrier A <=>                        *)
(*                   beal_cone_env_rel A si x x                              *)
(*   _ABS            carrier and relation of beal_cone_env_abs (D,r) for a   *)
(*                   valid pair                                              *)
(*   _ROWS           beal_cone_env_rows A is valid and has the carrier and   *)
(*                   the relation of A                                       *)
(*   _PROD_REL       the relation of beal_cone_env_prod A B for arbitrary    *)
(*                   arguments p q (BEAL_CONE_ENV_PROD has it for pairs)     *)
(*   _IXPI_EVAL, _IXFUN_UNIT, _IXPI_UNIT, _FORALL_IN_IXSUM,                  *)
(*   _FORALL_IN_IXSIGMA, _IXAPP_IXSUM, _PROD_BIJ, _PI_BIJ, _TAGS_BOUNDED     *)
(*                   facts on the codes of Tensor/tr_basic.ml and on sectors *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 73 of the 76 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_sector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rows.                                                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_rows",
 `:(idx->bool)#(idx->bool)#(idx->idx->bool)#(idx->beal_sector)#(idx->idx)`);;

let beal_cone_rows_carrier = new_definition
 `beal_cone_rows_carrier (R:beal_rows) = FST R`;;

let beal_cone_rows_index = new_definition
 `beal_cone_rows_index (R:beal_rows) = FST(SND R)`;;

let beal_cone_rows_alpha = new_definition
 `beal_cone_rows_alpha (R:beal_rows) = FST(SND(SND R))`;;

let beal_cone_rows_tag = new_definition
 `beal_cone_rows_tag (R:beal_rows) = FST(SND(SND(SND R)))`;;

let beal_cone_rows_equiv = new_definition
 `beal_cone_rows_equiv (R:beal_rows) = SND(SND(SND(SND R)))`;;

let beal_cone_rows = new_definition
 `beal_cone_rows (R:beal_rows) <=>
    FINITE (beal_cone_rows_index R) /\
    BIJ (beal_cone_rows_equiv R) (beal_cone_rows_carrier R)
        (ixpi (beal_cone_rows_index R) (beal_cone_rows_alpha R))`;;

(* The relation of rows, normalized to the carrier *)
let beal_cone_rows_rel = new_definition
 `beal_cone_rows_rel (R:beal_rows) (si:beal_sector) (x:idx) (y:idx) <=>
    x IN beal_cone_rows_carrier R /\ y IN beal_cone_rows_carrier R /\
    !i. i IN beal_cone_rows_index R /\
        beal_cone_sector_le (beal_cone_rows_tag R i) si
        ==> ixapp (beal_cone_rows_index R) (beal_cone_rows_equiv R x) i =
            ixapp (beal_cone_rows_index R) (beal_cone_rows_equiv R y) i`;;

(* ------------------------------------------------------------------------- *)
(* The type of environments.                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_cone_env_valid = new_definition
 `beal_cone_env_valid (D:idx->bool) (r:beal_sector->idx->idx->bool) <=>
    ?R. beal_cone_rows R /\ beal_cone_rows_carrier R = D /\
        beal_cone_rows_rel R = r`;;

let BEAL_CONE_ENV_EXISTS = prove
 (`?p:(idx->bool)#(beal_sector->idx->idx->bool).
        beal_cone_env_valid (FST p) (SND p)`,
  EXISTS_TAC
   `({}:idx->bool),
    beal_cone_rows_rel
     (({}:idx->bool),{ixunit},(\i:idx. ({}:idx->bool)),
      (\i:idx. beal_cone_sector_default),(\x:idx. x))` THEN
  REWRITE_TAC[beal_cone_env_valid] THEN
  EXISTS_TAC
   `(({}:idx->bool),{ixunit},(\i:idx. ({}:idx->bool)),
     (\i:idx. beal_cone_sector_default),(\x:idx. x)):beal_rows` THEN
  REWRITE_TAC[beal_cone_rows; beal_cone_rows_carrier; beal_cone_rows_index;
              beal_cone_rows_alpha; FINITE_SING;
              BIJ; INJ; SURJ; NOT_IN_EMPTY; ixpi; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[]);;

let BEAL_CONE_ENV_TYBIJ = new_type_definition "beal_env"
  ("beal_cone_env_abs","beal_cone_env_rep") BEAL_CONE_ENV_EXISTS;;

let beal_cone_env_carrier = new_definition
 `beal_cone_env_carrier (A:beal_env) = FST(beal_cone_env_rep A)`;;

let beal_cone_env_rel = new_definition
 `beal_cone_env_rel (A:beal_env) = SND(beal_cone_env_rep A)`;;

let BEAL_CONE_ENV_VALID = prove
 (`!A. beal_cone_env_valid (beal_cone_env_carrier A) (beal_cone_env_rel A)`,
  ASM_SMT_TAC[beal_cone_env_carrier; beal_cone_env_rel; BEAL_CONE_ENV_TYBIJ]);;

(* Every environment is presented by valid rows (the form of                 *)
(* BEAL_CONE_ENV_VALID that the proofs below use)                            *)
let BEAL_CONE_ENVIRONMENT_REL_ROWS = prove
 (`!A. ?R. beal_cone_rows R /\
           beal_cone_rows_carrier R = beal_cone_env_carrier A /\
           !si x y. beal_cone_env_rel A si x y <=> beal_cone_rows_rel R si x y`,
  ASM_SMT_TAC[BEAL_CONE_ENV_VALID; beal_cone_env_valid]);;

let BEAL_CONE_ENV_REL_IN = prove
 (`!A si x y. beal_cone_env_rel A si x y
              ==> x IN beal_cone_env_carrier A /\
                  y IN beal_cone_env_carrier A`,
  ASM_SMT_TAC[BEAL_CONE_ENVIRONMENT_REL_ROWS; beal_cone_rows_rel]);;

(* The carrier is the set of the points related to themselves *)
let BEAL_CONE_ENVIRONMENT_CARRIER = prove
 (`!A si x. x IN beal_cone_env_carrier A <=> beal_cone_env_rel A si x x`,
  ASM_SMT_TAC[BEAL_CONE_ENVIRONMENT_REL_ROWS; beal_cone_rows_rel]);;

let BEAL_CONE_ENV_EXT = prove
 (`!A B. A = B <=>
         !si x y. beal_cone_env_rel A si x y <=> beal_cone_env_rel B si x y`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `beal_cone_env_rep A = beal_cone_env_rep B` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM PAIR] THEN ASM_SIMP_TAC[PAIR_EQ;
      GSYM beal_cone_env_carrier; GSYM beal_cone_env_rel; EXTENSION;
      BEAL_CONE_ENVIRONMENT_CARRIER] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM];
    MESON_TAC[BEAL_CONE_ENV_TYBIJ]]);;

let beal_cone_rows_env = new_definition
 `beal_cone_rows_env (R:beal_rows) =
    beal_cone_env_abs(beal_cone_rows_carrier R,beal_cone_rows_rel R)`;;

(* Carrier and relation of an abstracted valid pair *)
let BEAL_CONE_ENVIRONMENT_ABS = prove
 (`!D r. beal_cone_env_valid D r
         ==> beal_cone_env_carrier (beal_cone_env_abs (D,r)) = D /\
             beal_cone_env_rel (beal_cone_env_abs (D,r)) = r`,
  ASM_SMT_TAC[beal_cone_env_carrier; beal_cone_env_rel; BEAL_CONE_ENV_TYBIJ]);;

let BEAL_CONE_ROWS_ENV = prove
 (`!R. beal_cone_rows R
       ==> beal_cone_env_carrier (beal_cone_rows_env R) =
           beal_cone_rows_carrier R /\
           beal_cone_env_rel (beal_cone_rows_env R) = beal_cone_rows_rel R`,
  ASM_SMT_TAC[beal_cone_rows_env; BEAL_CONE_ENVIRONMENT_ABS;
    beal_cone_env_valid]);;

let BEAL_CONE_ROWS_ALPHA_NONEMPTY = prove
 (`!R i. beal_cone_rows R /\ ~(beal_cone_rows_carrier R = {}) /\
         i IN beal_cone_rows_index R
         ==> ~(beal_cone_rows_alpha R i = {})`,
  ASM_SMT_TAC[beal_cone_rows; BIJ; INJ; TR_BASIC_IXPI_EQ_EMPTY]);;

(* Evaluation at an index is onto when all factors are nonempty *)
let BEAL_CONE_ENVIRONMENT_IXPI_EVAL = prove
 (`!J (al:idx->idx->bool) i a.
        FINITE J /\ (!j. j IN J ==> ~(al j = {})) /\ i IN J /\ a IN al i
        ==> ?z. z IN ixpi J al /\ ixapp J z i = a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?c:idx->idx. !j. j IN J ==> c j IN al j`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM; MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  EXISTS_TAC `ixfun J (\j:idx. if j = i then (a:idx) else c j)` THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN]);;

let BEAL_CONE_ROWS_ALPHA_FINITE = prove
 (`!R i. beal_cone_rows R /\ FINITE (beal_cone_rows_carrier R) /\
         ~(beal_cone_rows_carrier R = {}) /\ i IN beal_cone_rows_index R
         ==> FINITE (beal_cone_rows_alpha R i)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\x. ixapp (beal_cone_rows_index R) (beal_cone_rows_equiv R x)
                     (i:idx))
          (beal_cone_rows_carrier R)` THEN
  ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; BEAL_CONE_ENVIRONMENT_IXPI_EVAL;
    beal_cone_rows; BEAL_CONE_ROWS_ALPHA_NONEMPTY; BIJ; SURJ]);;

(* ------------------------------------------------------------------------- *)
(* Rows: atoms, products, finite products.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_cone_rows_atom = new_definition
 `beal_cone_rows_atom (si:beal_sector) (X:idx->bool) =
    ((X,{ixunit},(\i:idx. X),(\i:idx. si),
      (\x:idx. ixfun {ixunit} (\i:idx. x))):beal_rows)`;;

(* Functions on the one-point index set *)
let BEAL_CONE_ENVIRONMENT_IXFUN_UNIT = prove
 (`!x:idx. ixfun {ixunit} (\i:idx. x) = Ixl [x]`,
  REWRITE_TAC[ixfun; LIST_OF_SET_SING; MAP]);;

let BEAL_CONE_ENVIRONMENT_IXPI_UNIT = prove
 (`!X. ixpi {ixunit} (\i:idx. X) = {Ixl [x] | x IN X}`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; TR_BASIC_IN_IXPI; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:idx` THEN EQ_TAC THENL
   [ASM_SMT_TAC[ixfun; LIST_OF_SET_SING; MAP];
    DISCH_THEN(X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:idx. (x:idx)` THEN
    ASM_SIMP_TAC[ixfun; LIST_OF_SET_SING; MAP]]);;

let BEAL_CONE_ROWS_ATOM = prove
 (`!si X. beal_cone_rows (beal_cone_rows_atom si X) /\
          beal_cone_rows_carrier (beal_cone_rows_atom si X) = X`,
  REWRITE_TAC[beal_cone_rows; beal_cone_rows_atom; beal_cone_rows_carrier;
    beal_cone_rows_index; beal_cone_rows_alpha; beal_cone_rows_equiv; FINITE_SING;
    BEAL_CONE_ENVIRONMENT_IXFUN_UNIT; BEAL_CONE_ENVIRONMENT_IXPI_UNIT; BIJ; INJ;
    SURJ; IN_ELIM_THM; TR_BASIC_IDX_INJ] THEN
  MESON_TAC[]);;

let BEAL_CONE_ROWS_ATOM_REL = prove
 (`!si sj X x y.
        beal_cone_rows_rel (beal_cone_rows_atom si X) sj x y <=>
        x IN X /\ y IN X /\ (beal_cone_sector_le si sj ==> x = y)`,
  ASM_SMT_TAC[beal_cone_rows_rel; beal_cone_rows_atom; beal_cone_rows_carrier;
    beal_cone_rows_index; beal_cone_rows_equiv;
    beal_cone_rows_tag; TR_BASIC_IXAPP_IXFUN; FINITE_SING]);;

let beal_cone_rows_prod = new_definition
 `beal_cone_rows_prod (R:beal_rows) (S:beal_rows) =
    ((ixprod (beal_cone_rows_carrier R) (beal_cone_rows_carrier S),
      ixsum (beal_cone_rows_index R) (beal_cone_rows_index S),
      ixcase (beal_cone_rows_alpha R) (beal_cone_rows_alpha S),
      ixcase (beal_cone_rows_tag R) (beal_cone_rows_tag S),
      (\p. ixfun (ixsum (beal_cone_rows_index R) (beal_cone_rows_index S))
            (ixcase
              (\i. ixapp (beal_cone_rows_index R)
                         (beal_cone_rows_equiv R (ixfst p)) i)
              (\j. ixapp (beal_cone_rows_index S)
                         (beal_cone_rows_equiv S (ixsnd p)) j)))):beal_rows)`;;

(* Quantification over a sum of index sets, and the coordinates of a         *)
(* function on it                                                            *)
let BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSUM = prove
 (`!X Y (P:idx->bool).
        (!a. a IN ixsum X Y ==> P a) <=>
        (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let BEAL_CONE_ENVIRONMENT_IXAPP_IXSUM = prove
 (`!J1 J2 (f:idx->idx) g.
        FINITE J1 /\ FINITE J2
        ==> (!i. i IN J1
                 ==> ixapp (ixsum J1 J2) (ixfun (ixsum J1 J2) (ixcase f g))
                           (ixinl i) = f i) /\
            (!j. j IN J2
                 ==> ixapp (ixsum J1 J2) (ixfun (ixsum J1 J2) (ixcase f g))
                           (ixinr j) = g j)`,
  SIMP_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_FINITE_IXSUM;
           TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]);;

(* A product of two products as the product over the sum of the index sets *)
let BEAL_CONE_ENVIRONMENT_PROD_BIJ = prove
 (`!X Y J1 J2 (al1:idx->idx->bool) al2 e1 e2.
        FINITE J1 /\ FINITE J2 /\
        BIJ e1 X (ixpi J1 al1) /\ BIJ e2 Y (ixpi J2 al2)
        ==> BIJ (\p. ixfun (ixsum J1 J2)
                      (ixcase (\i. ixapp J1 (e1 (ixfst p)) i)
                              (\j. ixapp J2 (e2 (ixsnd p)) j)))
                (ixprod X Y) (ixpi (ixsum J1 J2) (ixcase al1 al2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!x y. x IN X /\ y IN X /\ (e1:idx->idx) x = e1 y ==> x = y`
   (fun inj1 -> UNDISCH_THEN
   `!x y. x IN Y /\ y IN Y /\ (e2:idx->idx) x = e2 y ==> x = y`
   (fun inj2 ->
  ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_IN_IXPI;
    BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSUM; TR_BASIC_IXCASE;
    TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_FINITE_IXSUM] THEN CONJ_TAC THENL
   [REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ;
                RIGHT_FORALL_IMP_THM; TR_BASIC_IXPAIR] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    X_GEN_TAC `x':idx` THEN DISCH_TAC THEN
    X_GEN_TAC `y':idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSUM;
                 TR_BASIC_IXCASE; TR_BASIC_FINITE_IXSUM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC inj1 THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC(ISPECL
       [`J1:idx->bool`; `al1:idx->idx->bool`; `al1:idx->idx->bool`]
       TR_BASIC_IXPI_EXT);
      MATCH_MP_TAC inj2 THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC(ISPECL
       [`J2:idx->bool`; `al2:idx->idx->bool`; `al2:idx->idx->bool`]
       TR_BASIC_IXPI_EXT)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPI; TR_BASIC_EXISTS_IN_IXPROD;
    BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSUM; TR_BASIC_IXCASE; TR_BASIC_IXPAIR] THEN
  X_GEN_TAC `h:idx->idx` THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!x. x IN ixpi (J2:idx->bool) al2 ==> ?y. y IN Y /\ (e2:idx->idx) y = x`
   (MP_TAC o SPEC `ixfun J2 (\j:idx. (h:idx->idx) (ixinr j))`) THEN
  UNDISCH_THEN
   `!x. x IN ixpi (J1:idx->bool) al1 ==> ?y. y IN X /\ (e1:idx->idx) y = x`
   (MP_TAC o SPEC `ixfun J1 (\i:idx. (h:idx->idx) (ixinl i))`) THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:idx` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x:idx`; `y:idx`] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSUM;
               TR_BASIC_IXCASE; TR_BASIC_IXAPP_IXFUN; TR_BASIC_FINITE_IXSUM])));;

let BEAL_CONE_ROWS_PROD = prove
 (`!R S. beal_cone_rows R /\ beal_cone_rows S
         ==> beal_cone_rows (beal_cone_rows_prod R S) /\
             beal_cone_rows_carrier (beal_cone_rows_prod R S) =
             ixprod (beal_cone_rows_carrier R) (beal_cone_rows_carrier S)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_rows; beal_cone_rows_prod; beal_cone_rows_carrier;
              beal_cone_rows_index; beal_cone_rows_alpha;
              beal_cone_rows_equiv] THEN
  REWRITE_TAC[GSYM beal_cone_rows_carrier; GSYM beal_cone_rows_index;
              GSYM beal_cone_rows_alpha; GSYM beal_cone_rows_equiv] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; BEAL_CONE_ENVIRONMENT_PROD_BIJ; ETA_AX]);;

let BEAL_CONE_ROWS_PROD_REL = prove
 (`!R S si p q.
        beal_cone_rows R /\ beal_cone_rows S
        ==> (beal_cone_rows_rel (beal_cone_rows_prod R S) si p q <=>
             p IN ixprod (beal_cone_rows_carrier R)
                         (beal_cone_rows_carrier S) /\
             q IN ixprod (beal_cone_rows_carrier R)
                         (beal_cone_rows_carrier S) /\
             beal_cone_rows_rel R si (ixfst p) (ixfst q) /\
             beal_cone_rows_rel S si (ixsnd p) (ixsnd q))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_rows; beal_cone_rows_rel; beal_cone_rows_prod;
              beal_cone_rows_carrier; beal_cone_rows_index;
              beal_cone_rows_alpha; beal_cone_rows_equiv;
              beal_cone_rows_tag] THEN
  REWRITE_TAC[GSYM beal_cone_rows_carrier; GSYM beal_cone_rows_index;
              GSYM beal_cone_rows_alpha; GSYM beal_cone_rows_equiv;
              GSYM beal_cone_rows_tag] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `p IN ixprod (beal_cone_rows_carrier R) (beal_cone_rows_carrier S)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `q IN ixprod (beal_cone_rows_carrier R) (beal_cone_rows_carrier S)` THEN
  ASM_SIMP_TAC[IMP_CONJ; BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSUM; TR_BASIC_IXCASE;
    BEAL_CONE_ENVIRONMENT_IXAPP_IXSUM; TR_BASIC_IXPROD_FST_SND]);;

let beal_cone_rows_pi = new_definition
 `beal_cone_rows_pi (K:idx->bool) (R:idx->beal_rows) =
    ((ixpi K (\k. beal_cone_rows_carrier (R k)),
      ixsigma K (\k. beal_cone_rows_index (R k)),
      (\p. beal_cone_rows_alpha (R (ixfst p)) (ixsnd p)),
      (\p. beal_cone_rows_tag (R (ixfst p)) (ixsnd p)),
      (\x. ixfun (ixsigma K (\k. beal_cone_rows_index (R k)))
            (\p. ixapp (beal_cone_rows_index (R (ixfst p)))
                       (beal_cone_rows_equiv (R (ixfst p))
                          (ixapp K x (ixfst p)))
                       (ixsnd p)))):beal_rows)`;;

(* Quantification over ixsigma J B *)
let BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSIGMA = prove
 (`!J B (P:idx->bool).
        (!p. p IN ixsigma J B ==> P p) <=>
        (!a b. a IN J /\ b IN B a ==> P (ixpair a b))`,
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN MESON_TAC[]);;

(* A product of products over K as the product over ixsigma K J *)
let BEAL_CONE_ENVIRONMENT_PI_BIJ = prove
 (`!K (X:idx->idx->bool) (J:idx->idx->bool) (al:idx->idx->idx->bool)
     (e:idx->idx->idx).
        FINITE K /\
        (!k. k IN K ==> FINITE (J k) /\ BIJ (e k) (X k) (ixpi (J k) (al k)))
        ==> BIJ (\x. ixfun (ixsigma K J)
                      (\p. ixapp (J (ixfst p))
                                 (e (ixfst p) (ixapp K x (ixfst p)))
                                 (ixsnd p)))
                (ixpi K X) (ixpi (ixsigma K J) (\p. al (ixfst p) (ixsnd p)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o REWRITE_RULE[BIJ; INJ; SURJ; FORALL_AND_THM;
      TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
      RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM CONJ_ASSOC])) THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  SUBGOAL_THEN `FINITE (ixsigma K (J:idx->idx->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSIGMA]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:idx->bool`; `X:idx->idx->bool`]
    TR_BASIC_IXAPP_IN_IXPI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ixpi K X
        ==> ixfun (ixsigma K J)
             (\p. ixapp ((J:idx->idx->bool) (ixfst p))
                        ((e:idx->idx->idx) (ixfst p) (ixapp K x (ixfst p)))
                        (ixsnd p)) IN
            ixpi (ixsigma K J) (\p. al (ixfst p) (ixsnd p))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI;
                 BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSIGMA;
                 TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[TR_BASIC_IXPI_EXT];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPI; BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSIGMA;
    TR_BASIC_IXPAIR] THEN
  X_GEN_TAC `h:idx->idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?c:idx->idx. !k. k IN K
                     ==> c k IN X k /\
                         (e:idx->idx->idx) k (c k) =
                         ixfun ((J:idx->idx->bool) k) (\j. h (ixpair k j))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM;
      TR_BASIC_IXFUN_IN_IXPI];
    ALL_TAC] THEN
  EXISTS_TAC `ixfun K (c:idx->idx)` THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_EQ;
               BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR;
               TR_BASIC_IXAPP_IXFUN]);;

let BEAL_CONE_ROWS_PI = prove
 (`!K R. FINITE K /\ (!k. k IN K ==> beal_cone_rows (R k))
         ==> beal_cone_rows (beal_cone_rows_pi K R) /\
             beal_cone_rows_carrier (beal_cone_rows_pi K R) =
             ixpi K (\k. beal_cone_rows_carrier (R k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_rows; beal_cone_rows_pi; beal_cone_rows_carrier;
              beal_cone_rows_index; beal_cone_rows_alpha;
              beal_cone_rows_equiv] THEN
  REWRITE_TAC[GSYM beal_cone_rows_carrier; GSYM beal_cone_rows_index;
              GSYM beal_cone_rows_alpha; GSYM beal_cone_rows_equiv] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXSIGMA] THEN
  MP_TAC(ISPECL
   [`K:idx->bool`; `\k:idx. beal_cone_rows_carrier (R k)`;
    `\k:idx. beal_cone_rows_index (R k)`;
    `\k:idx. beal_cone_rows_alpha (R k)`;
    `\k:idx. beal_cone_rows_equiv (R k)`] BEAL_CONE_ENVIRONMENT_PI_BIJ) THEN
  ASM_REWRITE_TAC[]);;

let BEAL_CONE_ROWS_PI_REL = prove
 (`!K R si x y.
        FINITE K /\ (!k. k IN K ==> beal_cone_rows (R k))
        ==> (beal_cone_rows_rel (beal_cone_rows_pi K R) si x y <=>
             x IN ixpi K (\k. beal_cone_rows_carrier (R k)) /\
             y IN ixpi K (\k. beal_cone_rows_carrier (R k)) /\
             !k. k IN K
                 ==> beal_cone_rows_rel (R k) si (ixapp K x k) (ixapp K y k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_rows; beal_cone_rows_rel; beal_cone_rows_pi;
              beal_cone_rows_carrier; beal_cone_rows_index;
              beal_cone_rows_alpha; beal_cone_rows_equiv;
              beal_cone_rows_tag] THEN
  REWRITE_TAC[GSYM beal_cone_rows_carrier; GSYM beal_cone_rows_index;
              GSYM beal_cone_rows_alpha; GSYM beal_cone_rows_equiv;
              GSYM beal_cone_rows_tag] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `x IN ixpi K (\k:idx. beal_cone_rows_carrier (R k))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y IN ixpi K (\k:idx. beal_cone_rows_carrier (R k))` THEN
  ASM_REWRITE_TAC[IMP_CONJ; BEAL_CONE_ENVIRONMENT_FORALL_IN_IXSIGMA;
    TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `!z k. z IN ixpi K (\k:idx. beal_cone_rows_carrier (R k)) /\ k IN K
          ==> ixapp K z k IN beal_cone_rows_carrier (R k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR;
    TR_BASIC_FINITE_IXSIGMA]);;

(* ------------------------------------------------------------------------- *)
(* Environments: rows, atoms, products.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_ENV_ROWS_EXISTS = prove
 (`!A. ?R. beal_cone_rows R /\ beal_cone_rows_env R = A`,
  ASM_SMT_TAC[beal_cone_env_valid; beal_cone_rows_env;
    BEAL_CONE_ENV_TYBIJ]);;

let beal_cone_env_rows = new_definition
 `beal_cone_env_rows (A:beal_env) =
    @R. beal_cone_rows R /\ beal_cone_rows_env R = A`;;

let BEAL_CONE_ENV_ROWS_ENV = prove
 (`!A. beal_cone_rows (beal_cone_env_rows A) /\
       beal_cone_rows_env (beal_cone_env_rows A) = A`,
  ASM_SMT_TAC[beal_cone_env_rows; BEAL_CONE_ENV_ROWS_EXISTS]);;

(* The chosen rows of an environment present it *)
let BEAL_CONE_ENVIRONMENT_ROWS = prove
 (`!A. beal_cone_rows (beal_cone_env_rows A) /\
       beal_cone_rows_carrier (beal_cone_env_rows A) =
       beal_cone_env_carrier A /\
       beal_cone_rows_rel (beal_cone_env_rows A) = beal_cone_env_rel A`,
  ASM_SMT_TAC[BEAL_CONE_ROWS_ENV; BEAL_CONE_ENV_ROWS_ENV]);;

let beal_cone_env_atom = new_definition
 `beal_cone_env_atom (si:beal_sector) (X:idx->bool) =
    beal_cone_env_abs
     (X,(\sj x y. x IN X /\ y IN X /\ (beal_cone_sector_le si sj ==> x = y)))`;;

(* The carrier and the relation of an atom *)
let BEAL_CONE_ENV_ATOM = prove
 (`!si X. beal_cone_env_carrier (beal_cone_env_atom si X) = X /\
          (!sj x y. beal_cone_env_rel (beal_cone_env_atom si X) sj x y <=>
                    x IN X /\ y IN X /\ (beal_cone_sector_le si sj ==> x = y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_env_atom] THEN
  MP_TAC(ISPECL
   [`X:idx->bool`;
    `\sj (x:idx) y.
        x IN X /\ y IN X /\ (beal_cone_sector_le si sj ==> x = y)`]
   BEAL_CONE_ENVIRONMENT_ABS) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[beal_cone_env_valid] THEN
  EXISTS_TAC `beal_cone_rows_atom si X` THEN
  REWRITE_TAC[BEAL_CONE_ROWS_ATOM; FUN_EQ_THM; BEAL_CONE_ROWS_ATOM_REL]);;

let beal_cone_env_prod = new_definition
 `beal_cone_env_prod (A:beal_env) (B:beal_env) =
    beal_cone_env_abs
     (ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B),
      (\si p q. p IN ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B) /\
                q IN ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B) /\
                beal_cone_env_rel A si (ixfst p) (ixfst q) /\
                beal_cone_env_rel B si (ixsnd p) (ixsnd q)))`;;

(* The product of two environments, with the relation for arbitrary          *)
(* arguments (BEAL_CONE_ENV_PROD below has it for pairs)                     *)
let BEAL_CONE_ENVIRONMENT_PROD_REL = prove
 (`!A B. beal_cone_env_carrier (beal_cone_env_prod A B) =
         ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B) /\
         (!si p q.
            beal_cone_env_rel (beal_cone_env_prod A B) si p q <=>
            p IN ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B) /\
            q IN ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B) /\
            beal_cone_env_rel A si (ixfst p) (ixfst q) /\
            beal_cone_env_rel B si (ixsnd p) (ixsnd q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_env_prod] THEN
  MP_TAC(ISPECL
   [`ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B)`;
    `\si p q. p IN ixprod (beal_cone_env_carrier A)
                          (beal_cone_env_carrier B) /\
              q IN ixprod (beal_cone_env_carrier A)
                          (beal_cone_env_carrier B) /\
              beal_cone_env_rel A si (ixfst p) (ixfst q) /\
              beal_cone_env_rel B si (ixsnd p) (ixsnd q)`]
   BEAL_CONE_ENVIRONMENT_ABS) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[beal_cone_env_valid] THEN
  EXISTS_TAC
   `beal_cone_rows_prod (beal_cone_env_rows A) (beal_cone_env_rows B)` THEN
  SIMP_TAC[BEAL_CONE_ROWS_PROD; BEAL_CONE_ENVIRONMENT_ROWS; FUN_EQ_THM;
           BEAL_CONE_ROWS_PROD_REL]);;

let BEAL_CONE_ENV_PROD = prove
 (`!A B. beal_cone_env_carrier (beal_cone_env_prod A B) =
         ixprod (beal_cone_env_carrier A) (beal_cone_env_carrier B) /\
         (!si x y x' y'.
            beal_cone_env_rel (beal_cone_env_prod A B) si
                              (ixpair x y) (ixpair x' y') <=>
            beal_cone_env_rel A si x x' /\ beal_cone_env_rel B si y y')`,
  ASM_SMT_TAC[BEAL_CONE_ENVIRONMENT_PROD_REL; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_BASIC_IXPAIR; BEAL_CONE_ENV_REL_IN]);;

let beal_cone_env_pi = new_definition
 `beal_cone_env_pi (K:idx->bool) (A:idx->beal_env) =
    beal_cone_env_abs
     (ixpi K (\k. beal_cone_env_carrier (A k)),
      (\si x y. x IN ixpi K (\k. beal_cone_env_carrier (A k)) /\
                y IN ixpi K (\k. beal_cone_env_carrier (A k)) /\
                !k. k IN K
                    ==> beal_cone_env_rel (A k) si (ixapp K x k) (ixapp K y k)))`;;

let BEAL_CONE_ENV_PI = prove
 (`!K A. FINITE K
         ==> beal_cone_env_carrier (beal_cone_env_pi K A) =
             ixpi K (\k. beal_cone_env_carrier (A k)) /\
             (!si x y.
                beal_cone_env_rel (beal_cone_env_pi K A) si x y <=>
                x IN ixpi K (\k. beal_cone_env_carrier (A k)) /\
                y IN ixpi K (\k. beal_cone_env_carrier (A k)) /\
                !k. k IN K
                    ==> beal_cone_env_rel (A k) si (ixapp K x k)
                                          (ixapp K y k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_cone_env_pi] THEN
  MP_TAC(ISPECL
   [`ixpi K (\k:idx. beal_cone_env_carrier (A k))`;
    `\si x y. x IN ixpi K (\k:idx. beal_cone_env_carrier (A k)) /\
              y IN ixpi K (\k:idx. beal_cone_env_carrier (A k)) /\
              !k. k IN K
                  ==> beal_cone_env_rel (A k) si (ixapp K x k) (ixapp K y k)`]
   BEAL_CONE_ENVIRONMENT_ABS) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[beal_cone_env_valid] THEN
  EXISTS_TAC `beal_cone_rows_pi K (\k:idx. beal_cone_env_rows (A k))` THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_PI; BEAL_CONE_ENVIRONMENT_ROWS; FUN_EQ_THM;
               BEAL_CONE_ROWS_PI_REL]);;

(* ------------------------------------------------------------------------- *)
(* Typed functions, local maps, isomorphisms.                                *)
(* ------------------------------------------------------------------------- *)

let beal_cone_env_typed = new_definition
 `beal_cone_env_typed (A:beal_env) (si:beal_sector) (f:idx->B) <=>
    !x y. beal_cone_env_rel A si x y ==> f x = f y`;;

let beal_cone_env_local = new_definition
 `beal_cone_env_local (A:beal_env) (B:beal_env) (f:idx->idx) <=>
    !si x y. beal_cone_env_rel A si x y
             ==> beal_cone_env_rel B si (f x) (f y)`;;

let beal_cone_env_is_iso = new_definition
 `beal_cone_env_is_iso (A:beal_env) (B:beal_env) (e:idx->idx) <=>
    BIJ e (beal_cone_env_carrier A) (beal_cone_env_carrier B) /\
    !si x y. x IN beal_cone_env_carrier A /\ y IN beal_cone_env_carrier A
             ==> (beal_cone_env_rel A si x y <=>
                  beal_cone_env_rel B si (e x) (e y))`;;

let BEAL_CONE_ENV_REL_REFL = prove
 (`!A si x. x IN beal_cone_env_carrier A ==> beal_cone_env_rel A si x x`,
  REWRITE_TAC[GSYM BEAL_CONE_ENVIRONMENT_CARRIER]);;

let BEAL_CONE_ENV_REL_ANTI = prove
 (`!A si sj x y. beal_cone_sector_le si sj /\ beal_cone_env_rel A sj x y
                 ==> beal_cone_env_rel A si x y`,
  ASM_SMT_TAC[BEAL_CONE_ENVIRONMENT_REL_ROWS; beal_cone_rows_rel;
    BEAL_CONE_SECTOR_LE_TRANS]);;

(* A finite family of sectors has an upper bound *)
let BEAL_CONE_ENVIRONMENT_TAGS_BOUNDED = prove
 (`!(tag:idx->beal_sector) J.
        FINITE J ==> ?si. !i. i IN J ==> beal_cone_sector_le (tag i) si`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[BEAL_CONE_SECTOR_LE_SUP_LEFT; BEAL_CONE_SECTOR_LE_SUP_RIGHT;
    BEAL_CONE_SECTOR_LE_TRANS]);;

(* Some sector types the identity *)
let BEAL_CONE_ENV_TYPED_EXISTS = prove
 (`!A. ?si. beal_cone_env_typed A si (\x:idx. x)`,
  GEN_TAC THEN
  X_CHOOSE_THEN `R:beal_rows` STRIP_ASSUME_TAC
   (SPEC_ALL BEAL_CONE_ENVIRONMENT_REL_ROWS) THEN
  ASM_REWRITE_TAC[beal_cone_env_typed; beal_cone_rows_rel] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_cone_rows]) THEN
  MP_TAC(ISPECL [`beal_cone_rows_tag R`; `beal_cone_rows_index R`]
    BEAL_CONE_ENVIRONMENT_TAGS_BOUNDED) THEN
  ASM_SMT_TAC[BIJ; INJ; TR_BASIC_IXPI_EXT]);;

let BEAL_CONE_ENV_TYPED_MONO = prove
 (`!A si sj (f:idx->B).
        beal_cone_env_typed A si f /\ beal_cone_sector_le si sj
        ==> beal_cone_env_typed A sj f`,
  REWRITE_TAC[beal_cone_env_typed] THEN MESON_TAC[BEAL_CONE_ENV_REL_ANTI]);;

let BEAL_CONE_ENV_TYPED_POST = prove
 (`!A si (f:idx->B) (g:B->C).
        beal_cone_env_typed A si f ==> beal_cone_env_typed A si (\x. g (f x))`,
  REWRITE_TAC[beal_cone_env_typed] THEN MESON_TAC[]);;

let BEAL_CONE_ENV_TYPED_COMP = prove
 (`!A B si (g:idx->C) f.
        beal_cone_env_typed B si g /\ beal_cone_env_local A B f
        ==> beal_cone_env_typed A si (\x. g (f x))`,
  REWRITE_TAC[beal_cone_env_typed; beal_cone_env_local] THEN MESON_TAC[]);;

let BEAL_CONE_ENV_LOCAL_COMP = prove
 (`!A B C f g.
        beal_cone_env_local B C g /\ beal_cone_env_local A B f
        ==> beal_cone_env_local A C (\x. g (f x))`,
  REWRITE_TAC[beal_cone_env_local] THEN MESON_TAC[]);;

(* Local maps into an atom (the map must send the carrier into Y) *)
let BEAL_CONE_ENV_LOCAL_ATOM = prove
 (`!A si Y f.
        (!x. x IN beal_cone_env_carrier A ==> f x IN Y)
        ==> (beal_cone_env_local A (beal_cone_env_atom si Y) f <=>
             beal_cone_env_typed A si f)`,
  ASM_SMT_TAC[beal_cone_env_local; beal_cone_env_typed; BEAL_CONE_ENV_ATOM;
    BEAL_CONE_SECTOR_LE_REFL; BEAL_CONE_ENV_REL_IN; BEAL_CONE_ENV_REL_ANTI]);;

let BEAL_CONE_ENV_TYPED_ATOM = prove
 (`!si X (f:idx->B). beal_cone_env_typed (beal_cone_env_atom si X) si f`,
  ASM_SMT_TAC[beal_cone_env_typed; BEAL_CONE_ENV_ATOM; BEAL_CONE_SECTOR_LE_REFL]);;

let BEAL_CONE_ENV_LOCAL_ID = prove
 (`!A. beal_cone_env_local A A (\x. x)`,
  REWRITE_TAC[beal_cone_env_local]);;

let BEAL_CONE_ENV_LOCAL_FST = prove
 (`!A B. beal_cone_env_local (beal_cone_env_prod A B) A ixfst`,
  SIMP_TAC[beal_cone_env_local; BEAL_CONE_ENVIRONMENT_PROD_REL]);;

let BEAL_CONE_ENV_LOCAL_SND = prove
 (`!A B. beal_cone_env_local (beal_cone_env_prod A B) B ixsnd`,
  SIMP_TAC[beal_cone_env_local; BEAL_CONE_ENVIRONMENT_PROD_REL]);;

let BEAL_CONE_ENV_LOCAL_PROD = prove
 (`!A B C f.
        (!x. x IN beal_cone_env_carrier A
             ==> f x IN ixprod (beal_cone_env_carrier B)
                               (beal_cone_env_carrier C))
        ==> (beal_cone_env_local A (beal_cone_env_prod B C) f <=>
             beal_cone_env_local A B (\x. ixfst (f x)) /\
             beal_cone_env_local A C (\x. ixsnd (f x)))`,
  ASM_SMT_TAC[beal_cone_env_local; BEAL_CONE_ENVIRONMENT_PROD_REL;
    BEAL_CONE_ENV_REL_IN]);;

let BEAL_CONE_ENV_IS_ISO_LOCAL = prove
 (`!A B e. beal_cone_env_is_iso A B e ==> beal_cone_env_local A B e`,
  REWRITE_TAC[beal_cone_env_is_iso; beal_cone_env_local] THEN
  MESON_TAC[BEAL_CONE_ENV_REL_IN]);;

let BEAL_CONE_ENV_IS_ISO_SYMM = prove
 (`!A B e e'.
        beal_cone_env_is_iso A B e /\
        (!x. x IN beal_cone_env_carrier A ==> e' (e x) = x) /\
        (!y. y IN beal_cone_env_carrier B
             ==> e' y IN beal_cone_env_carrier A /\ e (e' y) = y)
        ==> beal_cone_env_is_iso B A e'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_env_is_iso; BIJ; INJ; SURJ] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let BEAL_CONE_ENV_IS_ISO_TRANS = prove
 (`!A B C e d.
        beal_cone_env_is_iso A B e /\ beal_cone_env_is_iso B C d
        ==> beal_cone_env_is_iso A C (\x. d (e x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_env_is_iso; BIJ; INJ; SURJ] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let BEAL_CONE_ROWS_ENV_ATOM = prove
 (`!si X. beal_cone_rows_env (beal_cone_rows_atom si X) =
          beal_cone_env_atom si X`,
  ASM_SIMP_TAC[BEAL_CONE_ENV_EXT; BEAL_CONE_ENV_ATOM; BEAL_CONE_ROWS_ENV;
    BEAL_CONE_ROWS_ATOM; BEAL_CONE_ROWS_ATOM_REL]);;

let BEAL_CONE_ROWS_ENV_PROD = prove
 (`!R S. beal_cone_rows R /\ beal_cone_rows S
         ==> beal_cone_rows_env (beal_cone_rows_prod R S) =
             beal_cone_env_prod (beal_cone_rows_env R) (beal_cone_rows_env S)`,
  ASM_SIMP_TAC[BEAL_CONE_ENV_EXT; BEAL_CONE_ENVIRONMENT_PROD_REL;
    BEAL_CONE_ROWS_ENV; BEAL_CONE_ROWS_PROD; BEAL_CONE_ROWS_PROD_REL]);;

let BEAL_CONE_ROWS_ENV_PI = prove
 (`!K R. FINITE K /\ (!k. k IN K ==> beal_cone_rows (R k))
         ==> beal_cone_rows_env (beal_cone_rows_pi K R) =
             beal_cone_env_pi K (\k. beal_cone_rows_env (R k))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_EXT; BEAL_CONE_ENV_PI; BEAL_CONE_ROWS_ENV;
    BEAL_CONE_ROWS_PI; BEAL_CONE_ROWS_PI_REL] THEN
  ASM_SMT_TAC[TR_BASIC_IXPI_EQ; BEAL_CONE_ROWS_ENV]);;

type_invention_error := false;;
