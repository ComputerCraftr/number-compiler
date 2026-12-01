theory Fermat_Tripling_Roots
imports "HOL-Number_Theory.Number_Theory"
begin
function square_steps :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "square_steps k m a = (if k = 0 then a mod m else (square_steps (k - 1) m a)^2 mod m)"
  by pat_completeness auto
termination by lexicographic_order
lemma square_steps_power: "square_steps k m a = a^(2^k) mod m"
  by (induction k) (simp_all add: square_steps.simps power_Suc power_mult [symmetric] power_mod mult.commute)
lemma square_step:
  assumes "square_steps k m a = x" and "x^2 = m*q+r" and "r<m"
  shows "square_steps (Suc k) m a = r"
  using assms by (simp add: square_steps.simps)
method_setup prove_roots = \<open>
  Scan.succeed (fn ctxt => SIMPLE_METHOD' (SUBGOAL (fn (goal, i) =>
    let
      val (lhs, _) = HOLogic.dest_eq (HOLogic.dest_Trueprop goal);
      val (_, arguments) = strip_comb lhs;
      val (count, modulus, seed) = (case arguments of [n,m,a] =>
        (snd (HOLogic.dest_number n), snd (HOLogic.dest_number m), snd (HOLogic.dest_number a))
        | _ => error "expected concrete square_steps source");
      fun prove text = Goal.prove ctxt [] [] (Syntax.read_prop ctxt text)
        (fn {context, ...} => simp_tac context 1);
      fun nat n = string_of_int n;
      val m = nat modulus;
      val a = nat seed;
      val initial = prove ("square_steps 0 " ^ m ^ " " ^ a ^ " = " ^ nat (seed mod modulus));
      val narrow = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
        @{thms One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps};
      fun advance position (value, previous) =
        let
          val product = value * value;
          val q = product div modulus;
          val r = product mod modulus;
          val equation = prove ("(" ^ nat value ^ "::nat)^2 = " ^ m ^ " * " ^ nat q ^ " + " ^ nat r);
          val bound = prove ("(" ^ nat r ^ "::nat) < " ^ m);
          val result = Simplifier.simplify narrow (@{thm square_step} OF [previous, equation, bound]);
        in (r, result) end;
      val (_, result) = fold advance (1 upto count) (seed mod modulus, initial);
    in resolve_tac ctxt [result] i end)))
\<close>

lemma root_0: "(3::nat)^(2^0) mod 3 = 0"
proof -
  have receipt: "square_steps 0 3 3 = 0" by prove_roots
  show ?thesis using square_steps_power[of 0 3 3] receipt by metis
qed

lemma root_1: "(3::nat)^(2^1) mod 5 = 4"
proof -
  have receipt: "square_steps 1 5 3 = 4" by prove_roots
  show ?thesis using square_steps_power[of 1 5 3] receipt by metis
qed

lemma root_2: "(3::nat)^(2^3) mod 17 = 16"
proof -
  have receipt: "square_steps 3 17 3 = 16" by prove_roots
  show ?thesis using square_steps_power[of 3 17 3] receipt by metis
qed

lemma root_3: "(3::nat)^(2^7) mod 257 = 256"
proof -
  have receipt: "square_steps 7 257 3 = 256" by prove_roots
  show ?thesis using square_steps_power[of 7 257 3] receipt by metis
qed

lemma root_4: "(3::nat)^(2^15) mod 65537 = 65536"
proof -
  have receipt: "square_steps 15 65537 3 = 65536" by prove_roots
  show ?thesis using square_steps_power[of 15 65537 3] receipt by metis
qed

lemma root_5: "(3::nat)^(2^31) mod 4294967297 = 10324303"
proof -
  have receipt: "square_steps 31 4294967297 3 = 10324303" by prove_roots
  show ?thesis using square_steps_power[of 31 4294967297 3] receipt by metis
qed

lemma root_6: "(3::nat)^(2^63) mod 18446744073709551617 = 11860219800640380469"
proof -
  have receipt: "square_steps 63 18446744073709551617 3 = 11860219800640380469" by prove_roots
  show ?thesis using square_steps_power[of 63 18446744073709551617 3] receipt by metis
qed

lemma root_7: "(3::nat)^(2^127) mod 340282366920938463463374607431768211457 = 110780954395540516579111562860048860420"
proof -
  have receipt: "square_steps 127 340282366920938463463374607431768211457 3 = 110780954395540516579111562860048860420" by prove_roots
  show ?thesis using square_steps_power[of 127 340282366920938463463374607431768211457 3] receipt by metis
qed

lemma root_8: "(3::nat)^(2^255) mod 115792089237316195423570985008687907853269984665640564039457584007913129639937 = 5864545399742183862578018016183410025465491904722516203269973267547486512819"
proof -
  have receipt: "square_steps 255 115792089237316195423570985008687907853269984665640564039457584007913129639937 3 = 5864545399742183862578018016183410025465491904722516203269973267547486512819" by prove_roots
  show ?thesis using square_steps_power[of 255 115792089237316195423570985008687907853269984665640564039457584007913129639937 3] receipt by metis
qed

lemma tripling_projection_split:
  "((3::nat)^h*r) mod (F*(2^b)) = F*(((3^h*r) div F) mod (2^b)) + ((3^h*r) mod F)"
  by (rule mod_mult2_eq)

lemma tripling_projection_compose:
  "((3::nat)^a * ((3^b*r) mod M)) mod M = (3^(a+b)*r) mod M"
  by (simp add: power_add mult.assoc mod_mult_right_eq)

lemmas fermat_tripling_roots = root_0 root_1 root_2 root_3 root_4 root_5 root_6 root_7 root_8

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms square_steps_power square_step tripling_projection_split
      tripling_projection_compose root_0 root_1 root_2 root_3 root_4
      root_5 root_6 root_7 root_8}) then ()
    else error "Fermat source and carry proof depends on an oracle";
  val checked = @{thms square_steps_power square_step tripling_projection_split
    tripling_projection_compose root_0 root_1 root_2 root_3 root_4
    root_5 root_6 root_7 root_8};
  val _ = if not (Thm_Deps.has_skip_proof checked) then ()
    else error "Fermat source and carry proof has a skipped proof";
  val roots = @{thms fermat_tripling_roots};
  fun checked_root (index, th) =
    let
      val (lhs, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of th));
      val width = Integer.pow index 2;
      val modulus = Integer.pow width 2 + 1;
      val expected = Syntax.read_term @{context}
        ("(3::nat)^(2^" ^ string_of_int (width - 1) ^ ") mod " ^ string_of_int modulus);
      val _ = if lhs aconv expected then () else error "foreign Fermat source root";
      val (typ, value) = HOLogic.dest_number rhs;
      val _ = if typ = @{typ nat} andalso 0 <= value andalso value < modulus then ()
        else error "noncanonical Fermat source root";
    in string_of_int value end;
  val values = map_index checked_root roots;
  val _ = if length values = 9 then () else error "incomplete Fermat root export";
  val payload = "{\"version\":1,\"base\":3,\"roots\":[" ^ space_implode "," values ^ "]}\n";
  val _ = Export.export @{theory} (Path.explode_binding0 "fermat-tripling-roots-v1.json")
    [XML.Text payload];
\<close>

end
