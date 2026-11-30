theory Fermat_Four_Signed_Rotation
  imports Fermat_Integral_Ideal_Pepin_Bridge
begin

text \<open>The F4 source anchor is a finite checked equality.  Its four terminal
squarings are the signed rotation phases 19, 6, 12, 24, and 16 modulo 32.\<close>

lemma fermat_four_square:
  assumes anchor: "(3::nat)^n mod 65537 = a"
  shows "(3::nat)^(n*2) mod 65537 = a^2 mod 65537"
  using arg_cong[OF anchor, of "\<lambda>x. x^2 mod 65537"]
  by (simp only: power_mod power_mult)
lemma fermat_four_source_anchor: "(3::nat)^2048 mod 65537 = 65529"
proof -
  have p1: "(3::nat)^1 mod 65537 = 3" by simp
  have e1: "1 * 2 = (2::nat)" by simp
  have v1: "(3::nat)^2 mod 65537 = 9" by simp
  have p2: "(3::nat)^2 mod 65537 = 9"
    using fermat_four_square[OF p1] v1 by (simp only: e1)
  have e2: "2 * 2 = (4::nat)" by simp
  have v2: "(9::nat)^2 mod 65537 = 81" by simp
  have p4: "(3::nat)^4 mod 65537 = 81"
    using fermat_four_square[OF p2] v2 by (simp only: e2)
  have e3: "4 * 2 = (8::nat)" by simp
  have v3: "(81::nat)^2 mod 65537 = 6561" by simp
  have p8: "(3::nat)^8 mod 65537 = 6561"
    using fermat_four_square[OF p4] v3 by (simp only: e3)
  have e4: "8 * 2 = (16::nat)" by simp
  have v4: "(6561::nat)^2 mod 65537 = 54449" by simp
  have p16: "(3::nat)^16 mod 65537 = 54449"
    using fermat_four_square[OF p8] v4 by (simp only: e4)
  have e5: "16 * 2 = (32::nat)" by simp
  have v5: "(54449::nat)^2 mod 65537 = 61869" by simp
  have p32: "(3::nat)^32 mod 65537 = 61869"
    using fermat_four_square[OF p16] v5 by (simp only: e5)
  have e6: "32 * 2 = (64::nat)" by simp
  have v6: "(61869::nat)^2 mod 65537 = 19139" by simp
  have p64: "(3::nat)^64 mod 65537 = 19139"
    using fermat_four_square[OF p32] v6 by (simp only: e6)
  have e7: "64 * 2 = (128::nat)" by simp
  have v7: "(19139::nat)^2 mod 65537 = 15028" by simp
  have p128: "(3::nat)^128 mod 65537 = 15028"
    using fermat_four_square[OF p64] v7 by (simp only: e7)
  have e8: "128 * 2 = (256::nat)" by simp
  have v8: "(15028::nat)^2 mod 65537 = 282" by simp
  have p256: "(3::nat)^256 mod 65537 = 282"
    using fermat_four_square[OF p128] v8 by (simp only: e8)
  have e9: "256 * 2 = (512::nat)" by simp
  have v9: "(282::nat)^2 mod 65537 = 13987" by simp
  have p512: "(3::nat)^512 mod 65537 = 13987"
    using fermat_four_square[OF p256] v9 by (simp only: e9)
  have e10: "512 * 2 = (1024::nat)" by simp
  have v10: "(13987::nat)^2 mod 65537 = 8224" by simp
  have p1024: "(3::nat)^1024 mod 65537 = 8224"
    using fermat_four_square[OF p512] v10 by (simp only: e10)
  have e11: "1024 * 2 = (2048::nat)" by simp
  have v11: "(8224::nat)^2 mod 65537 = 65529" by simp
  have p2048: "(3::nat)^2048 mod 65537 = 65529"
    using fermat_four_square[OF p1024] v11 by (simp only: e11)
  show ?thesis by (rule p2048)
qed

lemma fermat_four_signed_rotation_anchor:
  "(2::nat) ^ 19 mod 65537 = 65529"
  by simp

lemma fermat_four_signed_rotation_steps:
  "(65529::nat)^2 mod 65537 = 64"
  "(64::nat)^2 mod 65537 = 4096"
  "(4096::nat)^2 mod 65537 = 65281"
  "(65281::nat)^2 mod 65537 = 65536"
  by simp_all

lemma fermat_four_signed_rotation_closure:
  "(19 * 2^4::nat) mod 32 = 16"
  "(2::nat)^16 mod 65537 = 65536"
  "(2::nat)^32 mod 65537 = 1"
  by simp_all

lemma fermat_four_pepin_terminal:
  "(3::nat) ^ 32768 mod 65537 = 65536"
proof -
  have e1: "2048 * 2 = (4096::nat)" by simp
  have v1: "(65529::nat)^2 mod 65537 = 64" by simp
  have p4096: "(3::nat)^4096 mod 65537 = 64"
    using fermat_four_square[OF fermat_four_source_anchor] v1 by (simp only: e1)
  have e2: "4096 * 2 = (8192::nat)" by simp
  have v2: "(64::nat)^2 mod 65537 = 4096" by simp
  have p8192: "(3::nat)^8192 mod 65537 = 4096"
    using fermat_four_square[OF p4096] v2 by (simp only: e2)
  have e3: "8192 * 2 = (16384::nat)" by simp
  have v3: "(4096::nat)^2 mod 65537 = 65281" by simp
  have p16384: "(3::nat)^16384 mod 65537 = 65281"
    using fermat_four_square[OF p8192] v3 by (simp only: e3)
  have e4: "16384 * 2 = (32768::nat)" by simp
  have v4: "(65281::nat)^2 mod 65537 = 65536" by simp
  have p32768: "(3::nat)^32768 mod 65537 = 65536"
    using fermat_four_square[OF p16384] v4 by (simp only: e4)
  show ?thesis by (rule p32768)
qed

lemma fermat_four_pepin_divisibility:
  "65537 dvd (3::nat)^32768 + 1"
proof -
  have "((3::nat)^32768 mod 65537 + 1) mod 65537 = 0"
    by (simp only: fermat_four_pepin_terminal; simp)
  then show ?thesis by (simp only: dvd_eq_mod_eq_0 mod_add_left_eq)
qed

theorem fermat_four_source_anchor_prime:
  "prime (65537::nat)"
proof -
  have modulus: "(2::nat)^(2^4) + 1 = 65537" by simp
  have exponent: "(2::nat)^(2^4 - 1) = 32768" by simp
  have result: "prime ((2::nat)^(2^4) + 1)"
    by (rule pepin_divisibility_implies_fermat_prime[of 4])
       (simp, simp only: modulus exponent fermat_four_pepin_divisibility)
  show ?thesis using result by (simp only: modulus)
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms fermat_four_source_anchor fermat_four_signed_rotation_anchor
      fermat_four_signed_rotation_steps fermat_four_signed_rotation_closure
      fermat_four_pepin_terminal
      fermat_four_pepin_divisibility fermat_four_source_anchor_prime}) then ()
  else error "Fermat F4 source anchor depends on an oracle";
\<close>

ML \<open>
  val anchor = @{thm fermat_four_source_anchor};
  val phase = @{thm fermat_four_signed_rotation_anchor};
  val _ = if Thm.prop_of anchor aconv @{prop "(3::nat)^2048 mod 65537 = 65529"}
    andalso Thm.prop_of phase aconv @{prop "(2::nat)^19 mod 65537 = 65529"}
    andalso null (Thm_Deps.all_oracles [anchor, phase]) then ()
    else error "Fermat F4 export is not backed by its exact source and phase facts";
  val payload = "{\"version\":1,\"base\":3,\"source_exponent\":2048,\"modulus\":65537,\"source_residue\":65529,\"rotation_base\":2,\"rotation_exponent\":19}\n";
  val _ = Export.export @{theory} (Path.explode_binding0 "fermat-four-source-anchor-v1.json")
    [XML.Text payload];
\<close>

end
