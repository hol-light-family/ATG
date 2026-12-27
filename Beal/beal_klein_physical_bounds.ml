(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): bounds for the physical invariants  *)
(* on the sphere. The file is a computation.                                 *)
(*                                                                           *)
(* Main results, with s = x^2 + y^2 + z^2 (beal_klein_vec_sq):               *)
(*   BEAL_KLEIN_PHYS_UPPER  |q| <= 0.114 s^2, |h| <= 0.27 s^3,               *)
(*                          -0.10 s^7 <= t <= 0.06 s^7                       *)
(*   BEAL_KLEIN_PHYS_LOWER  s^2 <= 18 |q| or s^3 <= 10 |h| or s^7 <= 100 |t| *)
(*                                                                           *)
(* Method: all inequalities are checked in homogeneous form. By the cyclic   *)
(* symmetry and the overall change of sign it is enough to check two         *)
(* simplicial cones (beal_klein_phys_conep: x, y >= z >= 0;                  *)
(* beal_klein_phys_conen: x, y >= 0 >= z). A cone is subdivided recursively  *)
(* (beal_klein_phys_cycle: rotate the coordinates; beal_klein_phys_fork:     *)
(* split along x = y) until the polynomial (for the disjunction of the       *)
(* lower bounds: one of the six polynomials, named by the leaf) is           *)
(* nonnegative on the cone.                                                  *)
(*                                                                           *)
(* The certificate check is BEAL_KLEIN_PHYS_CHECKED, for the seven tasks     *)
(* (six upper bounds and the lower bound), proved by                         *)
(* BEAL_KLEIN_PHYS_TASK_TAC (expand, REAL_POLY_CONV at each leaf, then all   *)
(* coefficients are seen to be nonnegative). The certificate is the pair of  *)
(* subdivision trees beal_klein_phys_trees t, written in the notation        *)
(* A x y = fork x y, B x y = cycle (fork x y), C x y = cycle (cycle (fork x  *)
(* y)), U = leaf kp (the constants beal_klein_phys_fork,                     *)
(* beal_klein_phys_cycle, beal_klein_phys_leaf, beal_klein_phys_kp, here     *)
(* without the prefix; the name of a leaf is used only by the lower-bound    *)
(* task). Leaves: 12 + 14 + 17 + 9 + 12 + 10 for the upper bounds kp, kn,    *)
(* hp, hn, tp, tn and 36 for the lower bound, 110 in all, at depth <= 7.     *)
(* The arithmetic at a leaf: the polynomial of the task (degree 4, 6 or 14   *)
(* in x, y, z; the invariants K, h, T have 3, 4, 18 terms), composed with    *)
(* the linear substitutions of the path, has only nonnegative coefficients   *)
(* (at most 120 monomials, coefficients below 2^42); hence it is             *)
(* nonnegative for x, y, z >= 0, which is what the leaf clause of            *)
(* beal_klein_phys_verify asks. Expanding every leaf from scratch costs      *)
(* 257,653 products of terms in all. The lemma that a certificate implies    *)
(* its conclusion is BEAL_KLEIN_PHYS_CHECK_OK (with                          *)
(* BEAL_KLEIN_PHYS_VERIFY_OK).                                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The directions and the certificates are datatypes (beal_klein_phys_dir  *)
(*   with constructors beal_klein_phys_kp, _kn, _hp, _hn, _tp, _tn;          *)
(*   beal_klein_phys_cert with beal_klein_phys_leaf, beal_klein_phys_cycle,  *)
(*   beal_klein_phys_fork); a task has the type (beal_klein_phys_dir)option. *)
(* - beal_klein_phys_verify is a proposition: at a leaf, that the leaf       *)
(*   polynomial is nonnegative on the octant x, y, z >= 0 (which             *)
(*   nonnegative coefficients imply); the transformations of the path act    *)
(*   on real vectors.                                                        *)
(* - The trees are written with the abbreviations A, B, C, U (and Kp, Kn,    *)
(*   Hp, Hn, Tn for the lower-bound task) bound by a let inside each         *)
(*   definition; expand with LET_DEF, LET_END_DEF, beal_klein_phys_tree_b,   *)
(*   beal_klein_phys_tree_c.                                                 *)
(* - Decimals are fractions.                                                 *)
(*                                                                           *)
(* Inputs: Beal/beal_klein_theory.ml, Beal/beal_klein_lattice.ml             *)
(* (BEAL_KLEIN_PACK_TAC).                                                    *)
(* BEAL_KLEIN_PHYS_UPPER and BEAL_KLEIN_PHYS_LOWER are two of the twelve     *)
(* physical laws (Beal/beal_klein_physical.ml).                              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_linear.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_lattice.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The target polynomials, with denominators cleared.                        *)
(* ------------------------------------------------------------------------- *)

let beal_klein_phys_dir_INDUCT,beal_klein_phys_dir_RECURSION = define_type
 "beal_klein_phys_dir = beal_klein_phys_kp | beal_klein_phys_kn |
                        beal_klein_phys_hp | beal_klein_phys_hn |
                        beal_klein_phys_tp | beal_klein_phys_tn";;

(* Upper bound in the given signed direction.                                *)

let beal_klein_phys_high = define
 `beal_klein_phys_high (v:beal_klein_vec) beal_klein_phys_kp = &171 *
   beal_klein_vec_sq v pow 2 - &500 * beal_klein_phys_bigk v /\
  beal_klein_phys_high v beal_klein_phys_kn = &171 * beal_klein_vec_sq v pow 2
    + &500 * beal_klein_phys_bigk v /\
  beal_klein_phys_high v beal_klein_phys_hp = &27 * beal_klein_vec_sq v pow 3
    - &100 * beal_klein_phys_h v /\
  beal_klein_phys_high v beal_klein_phys_hn = &27 * beal_klein_vec_sq v pow 3
    + &100 * beal_klein_phys_h v /\
  beal_klein_phys_high v beal_klein_phys_tp = &18 * beal_klein_vec_sq v pow 7
    - &25 * beal_klein_phys_bigt v /\
  beal_klein_phys_high v beal_klein_phys_tn = &6 * beal_klein_vec_sq v pow 7 +
    &5 * beal_klein_phys_bigt v`;;

(* Lower bound in the given signed direction.                                *)

let beal_klein_phys_low = define
 `beal_klein_phys_low (v:beal_klein_vec) beal_klein_phys_kp = &6 *
   beal_klein_phys_bigk v - beal_klein_vec_sq v pow 2 /\
  beal_klein_phys_low v beal_klein_phys_kn = --(&6 * beal_klein_phys_bigk v) -
    beal_klein_vec_sq v pow 2 /\
  beal_klein_phys_low v beal_klein_phys_hp = &10 * beal_klein_phys_h v -
    beal_klein_vec_sq v pow 3 /\
  beal_klein_phys_low v beal_klein_phys_hn = --(&10 * beal_klein_phys_h v) -
    beal_klein_vec_sq v pow 3 /\
  beal_klein_phys_low v beal_klein_phys_tp = &25 * beal_klein_phys_bigt v - &3
    * beal_klein_vec_sq v pow 7 /\
  beal_klein_phys_low v beal_klein_phys_tn = --(&25 * beal_klein_phys_bigt v)
    - &3 * beal_klein_vec_sq v pow 7`;;

(* A task is SOME d (the upper bound in direction d) or NONE (the            *)
(* disjunction of the lower bounds; then the leaf names the direction).      *)

let beal_klein_phys_poly = define
 `beal_klein_phys_poly NONE (v:beal_klein_vec) (d:beal_klein_phys_dir) =
   beal_klein_phys_low v d /\
  beal_klein_phys_poly (SOME e) v d = beal_klein_phys_high v e`;;

let beal_klein_phys_target = new_definition
 `beal_klein_phys_target (t:(beal_klein_phys_dir)option) (v:beal_klein_vec)
   <=> ?d. &0 <= beal_klein_phys_poly t v d`;;

(* ------------------------------------------------------------------------- *)
(* The cone certificate.                                                     *)
(* ------------------------------------------------------------------------- *)

let beal_klein_phys_rot = new_definition
 `beal_klein_phys_rot ((x,y,z):beal_klein_vec) = (y,z,x)`;;

let beal_klein_phys_left = new_definition
 `beal_klein_phys_left ((x,y,z):beal_klein_vec) = (x + y,y,z)`;;

let beal_klein_phys_right = new_definition
 `beal_klein_phys_right ((x,y,z):beal_klein_vec) = (x,x + y,z)`;;

let beal_klein_phys_cert_INDUCT,beal_klein_phys_cert_RECURSION = define_type
 "beal_klein_phys_cert = beal_klein_phys_leaf beal_klein_phys_dir
                       | beal_klein_phys_cycle beal_klein_phys_cert
                       | beal_klein_phys_fork beal_klein_phys_cert
                                              beal_klein_phys_cert";;

let beal_klein_phys_verify = define
 `(beal_klein_phys_verify (t:(beal_klein_phys_dir)option)
   (beal_klein_phys_leaf d) (f:beal_klein_vec->beal_klein_vec) <=>
        !x y z. &0 <= x /\ &0 <= y /\ &0 <= z
                ==> &0 <= beal_klein_phys_poly t (f (x,y,z)) d) /\
  (beal_klein_phys_verify t (beal_klein_phys_cycle c) f <=>
    beal_klein_phys_verify t c (f o beal_klein_phys_rot)) /\
  (beal_klein_phys_verify t (beal_klein_phys_fork a b) f <=>
        beal_klein_phys_verify t a (f o beal_klein_phys_left) /\
          beal_klein_phys_verify t b (f o beal_klein_phys_right))`;;

let BEAL_KLEIN_PHYS_VERIFY_OK = prove
 (`!t c f. beal_klein_phys_verify t c f
           ==> !x y z. &0 <= x /\ &0 <= y /\ &0 <= z
                       ==> beal_klein_phys_target t (f (x,y,z))`,
  GEN_TAC THEN MATCH_MP_TAC beal_klein_phys_cert_INDUCT THEN
  REWRITE_TAC[beal_klein_phys_verify] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_klein_phys_target] THEN MESON_TAC[];
    ASM_SMT_TAC[o_THM; beal_klein_phys_rot];
    MAP_EVERY X_GEN_TAC
     [`a:beal_klein_phys_cert`; `b:beal_klein_phys_cert`] THEN
    STRIP_TAC THEN
    X_GEN_TAC `f:beal_klein_vec->beal_klein_vec` THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISJ_CASES_TAC(REAL_ARITH `y <= x \/ x <= y`) THENL
     [UNDISCH_THEN
       `!f. beal_klein_phys_verify t a f
            ==> !x y z. &0 <= x /\ &0 <= y /\ &0 <= z
                        ==> beal_klein_phys_target t (f (x,y,z))`
       (MP_TAC o SPEC
         `(f:beal_klein_vec->beal_klein_vec) o beal_klein_phys_left`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`x - y:real`; `y:real`; `z:real`]) THEN
      ASM_REWRITE_TAC[o_THM; beal_klein_phys_left; REAL_SUB_ADD;
                      REAL_SUB_LE];
      UNDISCH_THEN
       `!f. beal_klein_phys_verify t b f
            ==> !x y z. &0 <= x /\ &0 <= y /\ &0 <= z
                        ==> beal_klein_phys_target t (f (x,y,z))`
       (MP_TAC o SPEC
         `(f:beal_klein_vec->beal_klein_vec) o beal_klein_phys_right`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:real`; `y - x:real`; `z:real`]) THEN
      ASM_REWRITE_TAC[o_THM; beal_klein_phys_right; REAL_SUB_ADD2;
                      REAL_SUB_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* The two fundamental cones.                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_PHYS_TRANSFER = prove
 (`!v w t. beal_klein_vec_sq v = beal_klein_vec_sq w /\ beal_klein_phys_bigk v
   = beal_klein_phys_bigk w /\ beal_klein_phys_h v = beal_klein_phys_h w /\
           beal_klein_phys_bigt v = beal_klein_phys_bigt w
           ==> beal_klein_phys_target t w ==> beal_klein_phys_target t v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_klein_phys_target] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  SPEC_TAC(`t:(beal_klein_phys_dir)option`,
           `t:(beal_klein_phys_dir)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [MATCH_MP_TAC beal_klein_phys_dir_INDUCT THEN
    ASM_REWRITE_TAC[beal_klein_phys_poly; beal_klein_phys_low];
    MATCH_MP_TAC beal_klein_phys_dir_INDUCT THEN
    ASM_REWRITE_TAC[beal_klein_phys_poly; beal_klein_phys_high]]);;

(* The target holds for v if it holds for the rotated or for the negated     *)
(* vector (each proof contains four small identities: the invariance of      *)
(* x^2 + y^2 + z^2, K, h, T).                                                *)

let BEAL_KLEIN_PHYS_OF_ROT = prove
 (`!v t. beal_klein_phys_target t (beal_klein_phys_rot v) ==>
   beal_klein_phys_target t v`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_KLEIN_PHYS_TRANSFER THEN
  SPEC_TAC(`v:beal_klein_vec`,`v:beal_klein_vec`) THEN
  BEAL_KLEIN_PACK_TAC [beal_klein_phys_rot]);;

let BEAL_KLEIN_PHYS_OF_NEG = prove
 (`!v t. beal_klein_phys_target t (beal_klein_vec_neg v) ==>
   beal_klein_phys_target t v`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_KLEIN_PHYS_TRANSFER THEN
  SPEC_TAC(`v:beal_klein_vec`,`v:beal_klein_vec`) THEN
  BEAL_KLEIN_PACK_TAC []);;

let beal_klein_phys_conep = new_definition
 `beal_klein_phys_conep ((x,y,z):beal_klein_vec) = (x + z,y + z,z)`;;

let beal_klein_phys_conen = new_definition
 `beal_klein_phys_conen ((x,y,z):beal_klein_vec) = (x,y,--z)`;;

let beal_klein_phys_check = new_definition
 `beal_klein_phys_check (t:(beal_klein_phys_dir)option)
   ((c1,c2):beal_klein_phys_cert#beal_klein_phys_cert) <=>
        beal_klein_phys_verify t c1 beal_klein_phys_conep /\
          beal_klein_phys_verify t c2 beal_klein_phys_conen`;;

let beal_klein_phys_sector = new_definition
 `beal_klein_phys_sector ((x,y,z):beal_klein_vec) <=> &0 <= x /\ &0 <= y /\ z
   <= x /\ z <= y`;;

let BEAL_KLEIN_PHYS_COVER = prove
 (`!v. beal_klein_phys_sector v \/ beal_klein_phys_sector (beal_klein_phys_rot
   v) \/ beal_klein_phys_sector (beal_klein_phys_rot (beal_klein_phys_rot v))
     \/
       beal_klein_phys_sector (beal_klein_vec_neg v) \/ beal_klein_phys_sector
         (beal_klein_phys_rot (beal_klein_vec_neg v)) \/
       beal_klein_phys_sector (beal_klein_phys_rot (beal_klein_phys_rot
         (beal_klein_vec_neg v)))`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_phys_sector; beal_klein_phys_rot;
              beal_klein_vec_neg] THEN REAL_ARITH_TAC);;

(* A certificate implies its conclusion.                                     *)

let BEAL_KLEIN_PHYS_CHECK_OK = prove
 (`!t c. beal_klein_phys_check t c ==> !v. beal_klein_phys_target t v`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(SYM(ISPEC `c:beal_klein_phys_cert#beal_klein_phys_cert`
    PAIR)) THEN
  REWRITE_TAC[beal_klein_phys_check] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u. beal_klein_phys_sector u ==> beal_klein_phys_target t u`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; beal_klein_phys_sector] THEN
    ASM_SMT_TAC[BEAL_KLEIN_PHYS_VERIFY_OK; beal_klein_phys_conep;
      beal_klein_phys_conen];
    ASM_SMT_TAC[BEAL_KLEIN_PHYS_COVER; BEAL_KLEIN_PHYS_OF_ROT;
      BEAL_KLEIN_PHYS_OF_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* The trees (data). They were found by testing for nonnegative              *)
(* coefficients with subdivisions against the longest spherical edge. A, B,  *)
(* C split, respectively, on xy, zx, yz; B and C include a cyclic reordering *)
(* before splitting.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The abbreviations B and C of the trees (A is beal_klein_phys_fork).       *)

let beal_klein_phys_tree_b = new_definition
 `beal_klein_phys_tree_b (x:beal_klein_phys_cert) (y:beal_klein_phys_cert) =
   beal_klein_phys_cycle (beal_klein_phys_fork x y)`;;

let beal_klein_phys_tree_c = new_definition
 `beal_klein_phys_tree_c (x:beal_klein_phys_cert) (y:beal_klein_phys_cert) =
   beal_klein_phys_cycle (beal_klein_phys_cycle (beal_klein_phys_fork x y))`;;

let beal_klein_phys_trees_kp = new_definition
 `beal_klein_phys_trees_kp =
        let A = beal_klein_phys_fork
        and B = beal_klein_phys_tree_b
        and C = beal_klein_phys_tree_c
        and U = beal_klein_phys_leaf beal_klein_phys_kp in
        ((A (B (B (B U U) U) (C U (C U U))) U),
         (A (B U (B (B U U) U)) U))`;;

let beal_klein_phys_trees_kn = new_definition
 `beal_klein_phys_trees_kn =
        let A = beal_klein_phys_fork
        and B = beal_klein_phys_tree_b
        and C = beal_klein_phys_tree_c
        and U = beal_klein_phys_leaf beal_klein_phys_kp in
        (U,
         (A (B (B U (A U (C U U))) U) (B (B (B (B (B U U) U) (C U (C U U)))
         U) U)))`;;

let beal_klein_phys_trees_hp = new_definition
 `beal_klein_phys_trees_hp =
        let A = beal_klein_phys_fork
        and B = beal_klein_phys_tree_b
        and C = beal_klein_phys_tree_c
        and U = beal_klein_phys_leaf beal_klein_phys_kp in
        (U,
         (A (B (B (B (B U (C U U)) U) (A (B U U) U)) (B U (C (B U U) U)))
         (B (B U (C (B U U) U)) U)))`;;

let beal_klein_phys_trees_hn = new_definition
 `beal_klein_phys_trees_hn =
        let A = beal_klein_phys_fork
        and B = beal_klein_phys_tree_b
        and C = beal_klein_phys_tree_c
        and U = beal_klein_phys_leaf beal_klein_phys_kp in
        ((A U (C (B U U) U)),
         (A U (B U (B (B U U) U))))`;;

let beal_klein_phys_trees_tp = new_definition
 `beal_klein_phys_trees_tp =
        let A = beal_klein_phys_fork
        and B = beal_klein_phys_tree_b
        and C = beal_klein_phys_tree_c
        and U = beal_klein_phys_leaf beal_klein_phys_kp in
        ((A U (C (B U U) U)),
         (A (B (B (B U U) U) (B U U)) (B (B U U) U)))`;;

let beal_klein_phys_trees_tn = new_definition
 `beal_klein_phys_trees_tn =
        let A = beal_klein_phys_fork
        and B = beal_klein_phys_tree_b
        and C = beal_klein_phys_tree_c
        and U = beal_klein_phys_leaf beal_klein_phys_kp in
        ((A U U),
         (A (B (B U (A U U)) U) (B (B U (C U U)) U)))`;;

let beal_klein_phys_trees_none = new_definition
 `beal_klein_phys_trees_none =
        let A = beal_klein_phys_fork
        and B = beal_klein_phys_tree_b
        and C = beal_klein_phys_tree_c
        and Kp = beal_klein_phys_leaf beal_klein_phys_kp
        and Kn = beal_klein_phys_leaf beal_klein_phys_kn
        and Hp = beal_klein_phys_leaf beal_klein_phys_hp
        and Hn = beal_klein_phys_leaf beal_klein_phys_hn
        and Tn = beal_klein_phys_leaf beal_klein_phys_tn in
        ((A (B Kp (C (B Kp (C (B Kp Tn) Kp)) Kp)) (C (B (B (B Hn Kp) Hn) (C
         (B Hn (C Tn Hn)) (C Kp Hn))) Kp)),
         (A (B (B (B Hp Tn) (A Hp (C Tn Kn))) (B Tn (C Hp (C (B Hp Tn)
         Hp)))) (B (B (B (B Kn Tn) (C (B Kn (C Tn Kn)) Kn)) (C (B Hp Tn)
         Hp)) (B Tn Tn))))`;;

let beal_klein_phys_trees_upper = define
 `beal_klein_phys_trees_upper beal_klein_phys_kp = beal_klein_phys_trees_kp /\
  beal_klein_phys_trees_upper beal_klein_phys_kn = beal_klein_phys_trees_kn /\
  beal_klein_phys_trees_upper beal_klein_phys_hp = beal_klein_phys_trees_hp /\
  beal_klein_phys_trees_upper beal_klein_phys_hn = beal_klein_phys_trees_hn /\
  beal_klein_phys_trees_upper beal_klein_phys_tp = beal_klein_phys_trees_tp /\
  beal_klein_phys_trees_upper beal_klein_phys_tn = beal_klein_phys_trees_tn`;;

let beal_klein_phys_trees = define
 `beal_klein_phys_trees NONE = beal_klein_phys_trees_none /\
  beal_klein_phys_trees (SOME d) = beal_klein_phys_trees_upper d`;;

(* The proof of the certificate check: at each leaf, normalize the           *)
(* polynomial by REAL_POLY_CONV and see that it is a sum of products of      *)
(* nonnegative numerals and powers of the nonnegative x, y, z.               *)

let BEAL_KLEIN_PHYS_POS_TAC =
  let rec POS_TAC gl =
   ((MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN POS_TAC) ORELSE
    (MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN POS_TAC) ORELSE
    (MATCH_MP_TAC REAL_POW_LE THEN POS_TAC) ORELSE
    (FIRST_ASSUM ACCEPT_TAC) ORELSE
    (MATCH_ACCEPT_TAC REAL_POS)) gl in
  POS_TAC;;

let BEAL_KLEIN_PHYS_TASK_TAC =
  REWRITE_TAC[beal_klein_phys_trees; beal_klein_phys_trees_upper;
    beal_klein_phys_trees_kp; beal_klein_phys_trees_kn;
              beal_klein_phys_trees_hp; beal_klein_phys_trees_hn;
                beal_klein_phys_trees_tp; beal_klein_phys_trees_tn;
              beal_klein_phys_trees_none; LET_DEF; LET_END_DEF;
                beal_klein_phys_tree_b; beal_klein_phys_tree_c] THEN
  REWRITE_TAC[beal_klein_phys_check; beal_klein_phys_verify] THEN
  REWRITE_TAC[o_THM; beal_klein_phys_rot; beal_klein_phys_left;
    beal_klein_phys_right; beal_klein_phys_conep; beal_klein_phys_conen;
              beal_klein_phys_poly; beal_klein_phys_high; beal_klein_phys_low]
                THEN
  REWRITE_TAC(BEAL_KLEIN_PHYS_DEFS @ BEAL_KLEIN_MAT_DEFS @
              BEAL_KLEIN_VEC_DEFS) THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN BEAL_KLEIN_PHYS_POS_TAC;;

(* The certificate check: 110 leaves.                                        *)

let BEAL_KLEIN_PHYS_CHECKED = prove
 (`!t. beal_klein_phys_check t (beal_klein_phys_trees t)`,
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [BEAL_KLEIN_PHYS_TASK_TAC;
    MATCH_MP_TAC beal_klein_phys_dir_INDUCT THEN REPEAT CONJ_TAC THEN
    BEAL_KLEIN_PHYS_TASK_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The bounds.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The conclusion of the certificates for all tasks.                         *)

let BEAL_KLEIN_PHYS_TARGET = prove
 (`!t v. beal_klein_phys_target t v`,
  MESON_TAC[BEAL_KLEIN_PHYS_CHECK_OK; BEAL_KLEIN_PHYS_CHECKED]);;

let BEAL_KLEIN_PHYS_UPPER = prove
 (`!v. abs(beal_klein_phys_q v) <= &114 / &1000 * beal_klein_vec_sq v pow 2 /\
       abs(beal_klein_phys_h v) <= &27 / &100 * beal_klein_vec_sq v pow 3 /\
       --(&10 / &100 * beal_klein_vec_sq v pow 7) <= beal_klein_phys_t v /\
       beal_klein_phys_t v <= &6 / &100 * beal_klein_vec_sq v pow 7`,
  GEN_TAC THEN
  MAP_EVERY (fun d -> MP_TAC(SPECL
     [mk_comb(`SOME:beal_klein_phys_dir->(beal_klein_phys_dir)option`,d);
      `v:beal_klein_vec`] BEAL_KLEIN_PHYS_TARGET))
   [`beal_klein_phys_kp`; `beal_klein_phys_kn`; `beal_klein_phys_hp`;
    `beal_klein_phys_hn`; `beal_klein_phys_tp`; `beal_klein_phys_tn`] THEN
  ASM_SMT_TAC[beal_klein_phys_target; beal_klein_phys_poly;
    beal_klein_phys_high; beal_klein_phys_q; beal_klein_phys_t]);;

let BEAL_KLEIN_PHYS_LOWER = prove
 (`!v. beal_klein_vec_sq v pow 2 <= &18 * abs(beal_klein_phys_q v) \/
       beal_klein_vec_sq v pow 3 <= &10 * abs(beal_klein_phys_h v) \/
       beal_klein_vec_sq v pow 7 <= &100 * abs(beal_klein_phys_t v)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`NONE:(beal_klein_phys_dir)option`; `v:beal_klein_vec`]
    BEAL_KLEIN_PHYS_TARGET) THEN
  REWRITE_TAC[beal_klein_phys_target; beal_klein_phys_poly] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:beal_klein_phys_dir` MP_TAC) THEN
  SPEC_TAC(`d:beal_klein_phys_dir`,`d:beal_klein_phys_dir`) THEN
  ASM_SMT_TAC[beal_klein_phys_dir_INDUCT; beal_klein_phys_low;
    beal_klein_phys_q; beal_klein_phys_t]);;
