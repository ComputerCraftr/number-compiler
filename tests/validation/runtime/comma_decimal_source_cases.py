"""Independent decimal inputs and values from the source-cycle phase-wrap controls."""

from __future__ import annotations

# These one-based phase-wrap indices have independent finite sector controls in
# the research record. The expected values below are direct signed collars.
N = int(
    "197947386605512658249086980791426940318379766496066400325368102308947806566169952058623100"
    "287957445402026463532274027307979349132337271084842700833736427528752887788139076741664093"
    "465238599031142334018326242981822272033251714954805353519592079055464704716013671729520051"
    "087546645610786171233806085961101993067413927569784094338804021139583252682204128966610805"
    "694265555439103965374001854858162623295047763908591143507183793247053129083421248107039376"
    "386136095993984057607888502348541998005633243828795556091947945946052918467607926961064246"
    "073419903867557127117668189828950840772808536584859028204549070659064400479164238965411562"
    "131424701625370438643786337551300809744103688937924614105374474291698557831506918216728436"
    "681264511455162143229713297319563303966815286704263190709761154840106460305516611957212044"
    "232659070853940623893787464314812255265703676392846153389450911440803383888854812231635915"
    "3927964356666685125650953898"
)
J = int(
    "412987897741075551721386432000585626756261097941935926524174511153629887422194940161632631"
    "551444002114527085075331317844064285533722550860310150119263552857871590720383471696957422"
    "980866029798627094374965713598604832058903583992754846747289661789199451541701176230013748"
    "317053947032016429044222426118174055140971496829273800132898753458845180283402727190058383"
    "092665981237606466345102358810495709405444687710365823885549357796296389914700472494683070"
    "736693739523221910198498460795411392809386696113890663111084500790147217993553834601351670"
    "955405604865048771866225042850157261365580484808347459128114472378605742411222525876615642"
    "464548193908528598874902522922189207503950857430035907325202865939988395589377758448835441"
    "990115281512024198141273719523121222962476292941815669661493647437978287464504447571260103"
    "198004888411141424306889955467189976051689431750750036750490759178123005078417942122678139"
    "790539578240561665528805154303567"
)


CASES = (
    (N - 1, 1, 929, -18),
    (N, 1, 929, 3),
    (N + 1, 1, 929, 34),
    (J, 2, 934, -82),
    (J + 1, 2, 934, -1),
    (J + 2, 2, 934, 91),
)


def first_wrap_cases() -> tuple[tuple[int, int], ...]:
    """Literal fixed-leading Entry outputs at offsets from the first wrap."""
    cases: list[tuple[int, int]] = []
    for offset in (1, 2, 23, 10**250 + 23):
        periods, residual = divmod(offset, 10)
        increment = 460 * periods
        increment += sum(10 * ((3 + digit) % 10) + 1 for digit in range(residual))
        cases.append((N + offset, 10**929 + 3 + increment))
    return tuple(cases)


def repeated_motif_case(motif: str, count: int = 120) -> tuple[int, int]:
    """Build one literal source with a bounded verified mixed decimal motif."""
    divisor = 460
    scale = 10 ** len(motif)
    block = int(motif)
    carry = 0
    states: list[int] = []
    blocks: list[int] = []
    seen: dict[int, int] = {}
    while carry not in seen:
        seen[carry] = len(states)
        states.append(carry)
        digit, carry = divmod(scale * carry + block, divisor)
        blocks.append(digit)
    prefix_size = seen[carry]
    prefix, period = blocks[:prefix_size], blocks[prefix_size:]
    repetitions, tail_size = divmod(count - prefix_size, len(period))
    inlet = states[prefix_size + tail_size]
    collar_width = 10**32
    correction = (3 - collar_width * inlet) % divisor
    low, remainder = divmod(collar_width * inlet + correction - 3, divisor)
    assert remainder == 0
    source = 0
    for digit in prefix + period * repetitions + period[:tail_size]:
        source = source * scale + digit
    source = source * collar_width + low
    expected = 10**929 + 3 + divisor * source
    text = str(expected)
    offset = len(text) - 32 - len(motif) * count
    assert text[offset : offset + len(motif) * count] == motif * count
    assert int(text[-32:]) == correction
    return N + 10 * source, expected


def cartier_case(count: int = 256) -> tuple[int, int]:
    """Build a literal binary-parity source with 256 decimal 3-digit blocks."""
    blocks = (125, 674)
    source = 0
    for index in range(count - 1, -1, -1):
        source = source * 1000 + blocks[index.bit_count() & 1]
    expected = 10**929 + 3 + 460 * source
    assert expected < 2 * 10**929 - 100
    return N + 10 * source, expected


def rational_operand_motif(
    *, changed: bool = False, low_digit: int = 5
) -> tuple[int, int]:
    """A real Entry with four equal input words at the 64-digit aperture."""
    offset = int("9876543212345678" * 4) * 10**64 + low_digit * 10**63 + 1000
    if changed:
        offset += 10**95
    return N + offset, 10**929 + 46 * offset + 3
