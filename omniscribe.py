"""
Omniscribe AI - offline study buddy (v0.9)

Maths module works fully offline.
Needs the 'sympy' library (install once from Pydroid 3: menu > Pip).
"""

import ast
import builtins
import datetime
import json
import os
import socket
import urllib.error
import urllib.request
from collections import Counter
import difflib
import re
import textwrap
import traceback

try:
    from sympy import (Symbol, Add, Poly, E, N, Rational,
                       exp, log, sin, cos, tan,
                       expand, factor, simplify, solve, diff, integrate)
    from sympy.parsing.sympy_parser import (
        parse_expr,
        standard_transformations,
        implicit_multiplication_application,
        convert_xor,
    )
except ImportError:
    print("sympy is not installed.")
    print("In Pydroid 3: menu > Pip > type 'sympy' > Install, then run again.")
    raise SystemExit

# Lets you type 5x instead of 5*x, and x^2 instead of x**2
TRANSFORMS = standard_transformations + (implicit_multiplication_application, convert_xor)
LOCALS = {"e": E}  # so e^x means Euler's number

KNOWN_WORDS = {"sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh",
               "asin", "acos", "atan", "exp", "log", "ln", "sqrt", "pi", "abs"}

TIPS = ("Tips: use ^ for powers (x^2), brackets for grouping, and x or * or × "
        "to multiply, like (x+2)(x+3).")


# ---------------------------------------------------------------
# Reading and showing maths
# ---------------------------------------------------------------

def fix_times_sign(text):
    """Phone keyboards often type × when you mean the letter x.
    × between two things (5×5, 2×x) is multiplying; anywhere else it's x."""
    out = []
    for i, ch in enumerate(text):
        if ch != "×":
            out.append(ch)
            continue
        prev = text[:i].rstrip()[-1:]
        nxt = text[i + 1:].lstrip()[:1]
        prev_ok = bool(prev) and (prev.isalnum() or prev in ").")
        next_ok = bool(nxt) and (nxt.isalnum() or nxt in "(.")
        out.append("*" if (prev_ok and next_ok) else "x")
    return "".join(out)


def clean(text):
    """Turn phone-keyboard symbols into things the maths library understands."""
    text = text.strip()
    if not text:
        raise ValueError("empty")
    for word in re.findall(r"[A-Za-z]{3,}", text):
        if word.lower() not in KNOWN_WORDS:
            raise ValueError("not maths")
    text = fix_times_sign(text)
    text = re.sub(r"√\s*(\d+(?:\.\d+)?|[A-Za-z]\w*)", r"sqrt(\1)", text)
    for old, new in (("·", "*"), ("÷", "/"), ("−", "-"), ("–", "-"),
                     ("²", "^2"), ("³", "^3"), ("√", "sqrt"), ("π", "pi")):
        text = text.replace(old, new)
    return text


def parse(text):
    return parse_expr(clean(text), local_dict=LOCALS, transformations=TRANSFORMS)


def show(expr):
    """Make answers easy to read: x**2 -> x^2, 2*x -> 2x, sqrt -> √."""
    if getattr(expr, "is_Float", False):
        return f"{float(expr):.10g}"
    s = str(expr)
    s = re.sub(r"\bI\b", "i", s)
    s = s.replace("**", "^")
    s = re.sub(r"exp\((\w+)\)", r"e^\1", s)
    s = s.replace("exp(", "e^(")
    s = re.sub(r"(?<![A-Za-z])log\(", "ln(", s)
    s = re.sub(r"(?<![A-Za-z])oo(?![A-Za-z])", "∞", s)
    s = re.sub(r"(?<=[\d\)])\*(?=[A-Za-z(])", "", s)
    s = re.sub(r"(?<![A-Za-z])sqrt\(", "√(", s)
    s = re.sub(r"(?<![A-Za-z])pi(?![A-Za-z])", "π", s)
    return s


def note(value):
    """For answers like 12/5 or √2, add the decimal version."""
    try:
        if value.is_number and not value.is_Integer and not value.is_Float:
            approx = N(value, 8)
            if approx.is_real:
                return f"   (≈ {float(approx):.8g})"
            re_part, im_part = approx.as_real_imag()
            sign = "+" if im_part >= 0 else "-"
            return f"   (≈ {float(re_part):.6g} {sign} {abs(float(im_part)):.6g}i)"
    except Exception:
        pass
    return ""


def split_equation(text):
    """Return (left - right, True) for an equation, or (expression, False)."""
    if text.count("=") > 1:
        raise ValueError("more than one =")
    if "=" in text:
        left, right = text.split("=", 1)
        return parse(left) - parse(right), True
    return parse(text), False


def pick_variable(expr, action):
    variables = sorted(expr.free_symbols, key=str)
    if not variables:
        return None
    if len(variables) == 1:
        return variables[0]
    names = ", ".join(str(v) for v in variables)
    choice = input(f"Which letter should I {action}? ({names}): ").strip()
    for v in variables:
        if str(v) == choice:
            return v
    print(f"I'll use {variables[0]}.")
    return variables[0]


def sort_solutions(sols):
    try:
        def key(s):
            re_part, im_part = N(s).as_real_imag()
            return (float(re_part), float(im_part))
        return sorted(sols, key=key)
    except Exception:
        return list(sols)


def works(expr, var, value):
    """Does this answer really satisfy the equation?"""
    try:
        result = simplify(expr.subs(var, value))
        if result == 0:
            return True
        return abs(complex(N(result))) < 1e-9
    except Exception:
        return False


# ---------------------------------------------------------------
# 1. Calculate / Solve
# ---------------------------------------------------------------

def solve_or_calculate():
    print("\nType a calculation, an equation, or several equations")
    print("separated by commas. Examples:")
    print("   5×5     2x+3=11     x^2-5x+6=0     x+y=10, x-y=2")
    text = input("> ").strip()
    if not text:
        print("You didn't type anything.")
        return
    parts = [p for p in re.split(r"[;,]", text) if p.strip()]
    if len(parts) >= 2 and all("=" in p for p in parts):
        solve_system(parts)
    else:
        solve_one(text)


def solve_one(text):
    expr, is_eq = split_equation(text)
    var = pick_variable(expr, "solve for")

    # No letters: plain calculation, or a true/false statement
    if var is None:
        if is_eq:
            verdict = "TRUE" if simplify(expr) == 0 else "FALSE"
            print(f"\nThere's no letter to solve for. The statement is {verdict}.")
        else:
            print("\nWorked out using the order of operations")
            print("(brackets, powers, × and ÷, then + and −).")
            print("Answer:", show(expr) + note(expr))
        return

    others = expr.free_symbols - {var}
    if not is_eq:
        print("\nThere's no '=' sign, so I'll find where it equals 0.")
    print("\nStep 1: Move everything to one side so it equals 0:")
    print("   ", show(expand(expr)), "= 0")

    poly = None
    if not others:
        try:
            poly = Poly(expand(expr), var)
        except Exception:
            poly = None

    degree = poly.degree() if poly is not None else None

    if degree == 1:
        a, b = poly.all_coeffs()
        print("Step 2: This is a linear equation (a·x + b = 0):")
        print(f"   a = {show(a)}, b = {show(b)}")
        print("Step 3: Move the number to the other side:")
        print(f"   {show(a * var)} = {show(-b)}")
        if a != 1:
            print(f"Step 4: Divide both sides by {show(a)}:")
            print(f"   {var} = {show(-b / a)}")

    elif degree == 2:
        a, b, c = poly.all_coeffs()
        print("Step 2: This is a quadratic equation (a·x² + b·x + c = 0):")
        print(f"   a = {show(a)}, b = {show(b)}, c = {show(c)}")
        step = 3
        factored = factor(expr)
        if factored != expand(expr):
            print("Step 3: Factor it:")
            print("   ", show(factored), "= 0")
            print("   Each bracket can be 0, so solve each one.")
            step = 4
        D = simplify(b ** 2 - 4 * a * c)
        print(f"Step {step}: Check the discriminant D = b² - 4ac:")
        print(f"   D = ({show(b)})² - 4×({show(a)})×({show(c)}) = {show(D)}")
        try:
            if D > 0:
                print("   D is positive: two different real answers.")
            elif D == 0:
                print("   D is zero: one repeated answer.")
            else:
                print("   D is negative: no real answers, only complex ones (with i).")
        except TypeError:
            pass
        print(f"Step {step + 1}: Quadratic formula (works every time):")
        print(f"   {var} = (-b ± √D) / 2a")
        print(f"   {var} = ({show(-b)} ± √({show(D)})) / {show(2 * a)}")

    elif degree is not None and degree >= 3:
        print(f"Step 2: This is a degree-{degree} polynomial.")
        factored = factor(expr)
        if factored != expand(expr):
            print("Step 3: Factor it:")
            print("   ", show(factored), "= 0")
            print("   Each bracket can be 0, so solve each one.")
        else:
            print("Step 3: It doesn't factor neatly, so I use a general method.")

    elif others:
        print(f"Step 2: There are other letters, so I solve for {var} in terms of them.")
    else:
        print("Step 2: This isn't a simple polynomial, so I use a general method.")

    try:
        sols = solve(expr, var)
    except Exception:
        sols = []

    if not sols:
        print(f"\nI couldn't find an exact answer for {var}. There may be none.")
        return

    sols = sort_solutions(sols)
    print(f"\nSolution{'s' if len(sols) != 1 else ''}:")
    for s in sols:
        print(f"   {var} = {show(s)}{note(s)}")
    if expr.has(sin, cos, tan):
        print("   (Trig equations repeat, so there are more answers than these.)")

    if not others:
        print("Check (put each answer back in):")
        for s in sols:
            ok = works(expr, var, s)
            print(f"   {var} = {show(s)}: {'[OK]' if ok else '[close - rounding]'}")


def solve_system(parts):
    exprs = []
    for p in parts:
        e, _ = split_equation(p)
        exprs.append(e)
    variables = sorted(set().union(*[e.free_symbols for e in exprs]), key=str)
    if not variables:
        print("\nThere are no letters to solve for.")
        return

    names = ", ".join(str(v) for v in variables)
    print(f"\nThis is a system: {len(exprs)} equations, {len(variables)} unknowns ({names}).")
    print("Step 1: Write each equation so it equals 0:")
    for e in exprs:
        print("   ", show(expand(e)), "= 0")
    print("Step 2: Solve them together (substitution / elimination):")

    try:
        sols = solve(exprs, variables, dict=True)
    except Exception:
        sols = []

    if not sols:
        print("\nNo solution: the equations can't all be true at once.")
        return

    print("\nSolution:")
    for sol in sols:
        print("   " + ",  ".join(f"{v} = {show(val)}" for v, val in sol.items()))
        ok = all(simplify(e.subs(sol)) == 0 for e in exprs)
        print("   Check:", "[OK] works in every equation" if ok else "[could not confirm]")
    if len(exprs) < len(variables):
        print("   (Fewer equations than unknowns, so answers use the other letters.)")


# ---------------------------------------------------------------
# 2. Simplify / expand / factor
# ---------------------------------------------------------------

def simplify_expression():
    text = input("\nExpression (e.g. (x+2)(x+3) or x^2-9): ").strip()
    if "=" in text:
        print("That has an '=' sign, so it's an equation. Use option 1 to solve it.")
        return
    expr = parse(text)
    if not expr.free_symbols:
        print("\nThere are no letters, so it's just a calculation.")
        print("Answer:", show(expr) + note(expr))
        return
    print("\nExpanded (brackets multiplied out):")
    print("   ", show(expand(expr)))
    print("Factored (written as a product):")
    print("   ", show(factor(expr)))
    print("Simplified (shortest tidy form):")
    print("   ", show(simplify(expr)))


# ---------------------------------------------------------------
# 3. Derivative
# ---------------------------------------------------------------

def diff_rule(term, var):
    if not term.has(var):
        return "a plain number, so it becomes 0"
    coeff, rest = term.as_independent(var, as_Add=False)
    pre = f"constant {show(coeff)} stays; " if coeff != 1 else ""
    if rest == var:
        return pre + f"d/d{var} of {var} is 1"
    if rest.is_Pow and rest.base == var and not rest.exp.has(var):
        return pre + "power rule: bring the power down, then reduce it by 1"
    if rest.is_Pow and not rest.base.has(var) and rest.exp.has(var):
        return pre + "exponential rule"
    if rest.func in (sin, cos, tan, exp, log) and len(rest.args) == 1:
        names = {
            sin: "the derivative of sin is cos",
            cos: "the derivative of cos is -sin",
            tan: "the derivative of tan is 1/cos²",
            exp: "e^x stays e^x",
            log: "the derivative of ln is 1/x",
        }
        text = names[rest.func]
        if rest.args[0] != var:
            text += ", then the chain rule (multiply by the derivative of the inside)"
        return pre + text
    if rest.is_Mul:
        return pre + "product rule (or quotient rule)"
    if rest.is_Pow:
        return pre + "power rule with the chain rule"
    return pre + "a combination of rules"


def derivative():
    text = input("\nExpression to differentiate (e.g. 3x^2 + sin(x)): ").strip()
    expr = parse(text)
    var = pick_variable(expr, "differentiate with respect to") or Symbol("x")

    if not expr.has(var):
        print("\nA plain number never changes, so its rate of change is 0.")
        print("Answer: 0")
        return

    work = expand(expr) if expr.is_polynomial(var) else expr
    if work != expr:
        print("\nStep 1: Multiply out the brackets:")
        print("   ", show(work))
    terms = Add.make_args(work)
    print("\nStep 2: Differentiate term by term:" if len(terms) > 1
          else "\nStep 2: Differentiate:")
    for t in terms:
        print(f"  • {show(t)}")
        print(f"      rule: {diff_rule(t, var)}")
        print(f"      gives: {show(diff(t, var))}")

    result = simplify(diff(expr, var))
    print("\nAnswer:")
    print(f"   d/d{var} = {show(result)}")


# ---------------------------------------------------------------
# 4. Integral
# ---------------------------------------------------------------

def int_rule(term, var):
    if not term.has(var):
        return f"a plain number c integrates to c{var}"
    coeff, rest = term.as_independent(var, as_Add=False)
    pre = f"constant {show(coeff)} stays; " if coeff != 1 else ""
    if rest == var:
        return pre + "power rule: raise the power by 1, then divide by it"
    if rest.is_Pow and rest.base == var and not rest.exp.has(var):
        if rest.exp == -1:
            return pre + f"1/{var} integrates to ln|{var}|"
        return pre + "power rule: raise the power by 1, then divide by the new power"
    if rest.func in (sin, cos, exp) and len(rest.args) == 1 and rest.args[0] == var:
        names = {sin: "the integral of sin is -cos",
                 cos: "the integral of cos is sin",
                 exp: "e^x integrates to e^x"}
        return pre + names[rest.func]
    return pre + "needs a special method (substitution or by parts)"


def integral():
    text = input("\nExpression to integrate (e.g. 2x + 1): ").strip()
    expr = parse(text)
    var = pick_variable(expr, "integrate with respect to") or Symbol("x")

    lower = input("Lower limit (press Enter for none): ").strip()
    upper = ""
    if lower:
        upper = input("Upper limit: ").strip()
        if not upper:
            print("No upper limit given, so I'll do the plain integral.")
            lower = ""

    work = expand(expr) if expr.is_polynomial(var) else expr
    if work != expr:
        print("\nStep 1: Multiply out the brackets:")
        print("   ", show(work))
    terms = Add.make_args(work)
    print("\nStep 2: Integrate term by term:" if len(terms) > 1
          else "\nStep 2: Integrate:")
    for t in terms:
        print(f"  • {show(t)}")
        print(f"      rule: {int_rule(t, var)}")
        print(f"      gives: {show(integrate(t, var))}")

    antiderivative = integrate(expr, var)

    if not lower:
        print("\nAnswer (don't forget + C):")
        print(f"   ∫ {show(expr)} d{var} = {show(antiderivative)} + C")
        try:
            if simplify(diff(antiderivative, var) - expr) == 0:
                print("Check: differentiating the answer gives back the original [OK]")
        except Exception:
            pass
        return

    a, b = parse(lower), parse(upper)
    print("\nStep 3: Plug in the limits: F(upper) - F(lower)")
    try:
        print(f"   F({show(b)}) = {show(antiderivative.subs(var, b))}")
        print(f"   F({show(a)}) = {show(antiderivative.subs(var, a))}")
    except Exception:
        pass
    value = integrate(expr, (var, a, b))
    print("\nAnswer:")
    print(f"   ∫ from {show(a)} to {show(b)} = {show(value)}{note(value)}")


# ---------------------------------------------------------------
# CODING HELPER
# ---------------------------------------------------------------

WIDTH = 60


def say(text, indent=0, bullet=""):
    """Print text wrapped to fit a phone screen."""
    first = " " * indent + bullet
    rest = " " * (indent + len(bullet))
    print(textwrap.fill(text, width=WIDTH, initial_indent=first, subsequent_indent=rest))


# (error name, words to look for in the message, what it means, how to fix)
ERRORS = [
    # --- Syntax errors (Python can't even read the code) ---
    ("SyntaxError", "expected ':'",
     "Python expects a colon : at the end of this line.",
     "Add : at the end of every if, elif, else, for, while, def, class and try line."),
    ("SyntaxError", "unterminated string",
     "A piece of text was opened with a quote but never closed.",
     "Make sure every opening quote ' or \" has a matching closing quote on the same line."),
    ("SyntaxError", "eol while scanning",
     "A piece of text was opened with a quote but never closed.",
     "Make sure every opening quote ' or \" has a matching closing quote on the same line."),
    ("SyntaxError", "never closed",
     "A bracket ( [ or { was opened but never closed.",
     "Count your brackets: every ( needs a ), every [ needs a ], every { needs a }. "
     "Check this line and the line before it."),
    ("SyntaxError", "unmatched",
     "There is a closing bracket with no matching opening bracket.",
     "Remove the extra ) ] or }, or add the missing opening bracket."),
    ("SyntaxError", "unexpected eof",
     "Python reached the end of your code while something was still unfinished.",
     "Look for a missing closing bracket or quote, or a line ending in a colon "
     "with nothing under it."),
    ("SyntaxError", "forgot a comma",
     "Two things are side by side with no comma between them.",
     "Add a comma between items in a list, a function call or print()."),
    ("SyntaxError", "'=='",
     "You used = (store a value) where you needed a comparison.",
     "Use == to compare two things, like if x == 5:. A single = stores a value."),
    ("SyntaxError", "cannot assign",
     "The left side of = must be a variable name.",
     "Write variable = value, like age = 5. You can't assign to numbers, text or "
     "function calls. To compare, use ==."),
    ("SyntaxError", "missing parentheses",
     "print needs brackets in Python 3.",
     "Write print('hello') instead of print 'hello'."),
    ("SyntaxError", "invalid decimal literal",
     "A number is stuck directly to letters, like 2x.",
     "Variable names can't start with a digit. To multiply, write 2*x."),
    ("SyntaxError", "line continuation",
     "There is a stray backslash \\ in the code.",
     "Remove the \\ or make sure nothing comes after it on that line."),
    ("SyntaxError", "invalid syntax",
     "Python couldn't understand this line. It is usually a typo: a missing or extra "
     "bracket, quote, comma, colon or operator, or a misspelled keyword.",
     "Check this line AND the line above it. Look at brackets, quotes, colons, and the "
     "spelling of if / else / for / while / def."),
    ("SyntaxError", "",
     "Python couldn't understand this line.",
     "Check this line and the one above it for typos: brackets, quotes, colons, commas."),
    ("IndentationError", "expected an indented block",
     "A line ending with a colon needs at least one indented line under it.",
     "Indent the next line (4 spaces), or write pass if the block should do nothing."),
    ("IndentationError", "unexpected indent",
     "This line is indented, but nothing above it asks for indentation.",
     "Remove the extra spaces at the start so it lines up with the code above."),
    ("IndentationError", "unindent",
     "This line's spacing doesn't match any earlier block.",
     "Make the spaces at the start line up exactly with the block it belongs to."),
    ("IndentationError", "",
     "The spacing at the start of a line is wrong.",
     "Use 4 spaces for each level, and don't mix tabs and spaces."),
    ("TabError", "",
     "You mixed tabs and spaces for indentation.",
     "Use only spaces (4 per level) for indentation."),
    # --- Runtime errors (the code runs, then something goes wrong) ---
    ("NameError", "",
     "You used a name Python doesn't know.",
     "Check spelling and capital letters (Name is not name). Create the variable before "
     "using it. If it's text, put it in quotes. If it comes from a library, import it."),
    ("UnboundLocalError", "",
     "You used a variable inside a function before giving it a value there.",
     "Give it a value inside the function first, or pass it in as a parameter."),
    ("TypeError", "can only concatenate str",
     "You tried to join text and a number with +.",
     "Turn the number into text with str(), or use an f-string: f'Age: {age}'."),
    ("TypeError", "unsupported operand",
     "You tried to do maths with things that don't mix, like text and a number. "
     "Remember input() always gives text.",
     "Convert first: int(...) or float(...) for numbers, str(...) for text."),
    ("TypeError", "not callable",
     "You put brackets () after something that isn't a function.",
     "Remove the (), or check you didn't name a variable the same as a function "
     "(like sum or list)."),
    ("TypeError", "positional argument",
     "The number of values you gave a function doesn't match what it expects.",
     "Check the function's def line and give it exactly the inputs it asks for."),
    ("TypeError", "nonetype",
     "You used None (nothing) as if it were a real value. A function with no "
     "return gives back None.",
     "Make sure the function returns a value, and check the variable isn't None."),
    ("TypeError", "not iterable",
     "You tried to loop over something that can't be looped over, like a single number.",
     "Loop over a list, some text, or range(n) instead."),
    ("TypeError", "not subscriptable",
     "You used [ ] on something that doesn't support it.",
     "Only lists, text, tuples and dictionaries can use [index]."),
    ("TypeError", "indices must be integers",
     "A list position must be a whole number.",
     "Use an int for the position, like my_list[int(i)]."),
    ("TypeError", "",
     "You used a value of the wrong type for this operation.",
     "Check each value's type with type(x), and convert with int(), float() or str()."),
    ("ValueError", "invalid literal for int",
     "You asked Python to turn text into a whole number, but the text isn't one.",
     "Make sure only digits are typed (no letters, spaces or decimals). Use try/except "
     "to handle bad input."),
    ("ValueError", "could not convert string to float",
     "You asked Python to turn text into a decimal number, but the text isn't a number.",
     "Make sure only a number is typed. Use try/except to handle bad input."),
    ("ValueError", "math domain error",
     "A maths function got a number it can't handle, like the square root of a negative.",
     "Check the number is allowed: sqrt needs 0 or more, log needs more than 0."),
    ("ValueError", "unpack",
     "The number of variables on the left doesn't match the number of values on the right.",
     "Make both sides have the same count."),
    ("ValueError", "",
     "A function got a value of the right type but a bad value.",
     "Check what the function accepts and what you are giving it."),
    ("ZeroDivisionError", "",
     "You divided by zero, which isn't possible.",
     "Check the number you divide by isn't 0 first: if b != 0: ..."),
    ("IndexError", "",
     "You asked for a list position that doesn't exist. Lists start at 0, so a list of "
     "3 items has positions 0, 1 and 2.",
     "Use positions from 0 to len(list)-1, or loop with: for item in my_list:"),
    ("KeyError", "",
     "The dictionary doesn't have that key.",
     "Check spelling and capitals, test with: if key in d, or use d.get(key)."),
    ("AttributeError", "nonetype",
     "You tried to use a method on None (nothing). A function with no return gives None.",
     "Make sure the function returns something, and check the variable isn't None."),
    ("AttributeError", "",
     "That kind of thing doesn't have the method or property you used.",
     "Check the spelling (append, not apend). Use dir(x) to see what is available."),
    ("ModuleNotFoundError", "",
     "Python can't find that library.",
     "Install it in Pydroid 3: menu > Pip. Check the spelling (it is case-sensitive). "
     "Some libraries install under a different name than you import."),
    ("ImportError", "",
     "Something couldn't be imported from that library.",
     "Check the spelling, and that the library is installed (menu > Pip)."),
    ("FileNotFoundError", "",
     "The file or folder doesn't exist at that path.",
     "Check the name and location. Use the full path, like /storage/emulated/0/..."),
    ("PermissionError", "",
     "Python isn't allowed to use that file or folder.",
     "Try a different folder, or check Pydroid has storage permission."),
    ("RecursionError", "",
     "A function keeps calling itself and never stops.",
     "Add a stopping condition that returns without calling the function again."),
    ("EOFError", "",
     "input() was called but there was nothing to read.",
     "Make sure there is a line to type when the program asks for input."),
    ("OverflowError", "",
     "A number got too big for this calculation.",
     "Use smaller numbers, or a different method."),
    ("AssertionError", "",
     "An assert check in the code failed.",
     "Look at the assert line: the condition after it was False."),
    ("StopIteration", "",
     "You asked for the next item, but there are no more.",
     "Check you aren't calling next() too many times."),
    ("RuntimeError", "",
     "Something went wrong while the program was running.",
     "Read the message: it usually says what is wrong."),
]


def rank(entry):
    """Specific hints beat the generic 'invalid syntax' note."""
    key = entry[1]
    return (key not in ("", "invalid syntax"), len(key))


def explain_text(exc_type, message):
    """Find the best plain-English entry for this error."""
    msg = message.lower()
    for cls in exc_type.__mro__:
        best = None
        for entry in ERRORS:
            if entry[0] != cls.__name__:
                continue
            if entry[1] and entry[1] not in msg:
                continue
            if best is None or rank(entry) > rank(best):
                best = entry
        if best:
            return best
    return None


def extra_hints(exc, env):
    """Spelling suggestions for NameError and AttributeError."""
    hints = []
    message = str(exc)
    if isinstance(exc, NameError):
        m = re.search(r"name '(\w+)' is not defined", message)
        if m:
            pool = list(env.keys()) + dir(builtins)
            close = difflib.get_close_matches(m.group(1), pool, n=2, cutoff=0.7)
            if close:
                hints.append("Did you mean: " + ", ".join(close) + "?")
    elif isinstance(exc, AttributeError):
        m = re.search(r"'(\w+)' object has no attribute '(\w+)'", message)
        if m:
            kinds = {"str": str, "list": list, "dict": dict, "int": int,
                     "float": float, "tuple": tuple, "set": set}
            kind = kinds.get(m.group(1))
            if kind:
                close = difflib.get_close_matches(m.group(2), dir(kind), n=2, cutoff=0.6)
                if close:
                    hints.append("Did you mean: " + ", ".join(close) + "?")
    return hints


def print_explanation(exc_type, message, env=None, exc=None):
    entry = explain_text(exc_type, message)
    if entry:
        print("\nWhat it means:")
        say(entry[2], 2)
        print("How to fix it:")
        say(entry[3], 2)
    else:
        print("\nI don't have a plain-English note for this error yet.")
        say("Read the message above: it usually says what went wrong and on which line.", 0)
    if exc is not None:
        for hint in extra_hints(exc, env or {}):
            print()
            say(hint, 0)


def report_syntax_error(err, lines):
    print("\n--- Problem found (before running) ---")
    lineno = err.lineno
    if lineno and 1 <= lineno <= len(lines):
        print(f"Line {lineno}:")
        print("   " + lines[lineno - 1].rstrip())
        if err.offset and err.offset > 0:
            print("   " + " " * (err.offset - 1) + "^")
    say(f"{type(err).__name__}: {err.msg}")
    print_explanation(type(err), err.msg)


def report_runtime_error(exc, lines, env):
    lineno = None
    for frame in traceback.extract_tb(exc.__traceback__):
        if frame.filename == "<your code>":
            lineno = frame.lineno
    print("\n--- Problem found ---")
    if lineno and 1 <= lineno <= len(lines):
        print(f"Line {lineno}:  {lines[lineno - 1].strip()}")
    say(f"{type(exc).__name__}: {exc}")
    print_explanation(type(exc), str(exc), env, exc)


def read_code():
    print("\nType or paste your Python code, one line at a time.")
    print("Press Enter after each line.")
    print("When you're finished, type DONE and press Enter.")
    print("(Or type FILE first to load a .py file from your phone.)")
    lines = []
    blanks = 0
    while True:
        line = input("code> " if not lines else "  ...> ")
        word = line.strip().strip(".!").lower()
        if word in ("done", "end", "run", "finish"):
            break
        if word == "file" and not lines:
            path = input("File path: ").strip().strip("'\"")
            with open(path, encoding="utf-8") as f:
                return f.read()
        if line.strip() == "":
            blanks += 1
            if blanks >= 2 and lines:   # two empty lines in a row also finishes
                break
        else:
            blanks = 0
        lines.append(line.replace("\t", "    "))
    count = len([ln for ln in lines if ln.strip()])
    print(f"Got {count} line{'s' if count != 1 else ''} of code.")
    return "\n".join(lines) + "\n"


def run_code(code):
    lines = code.splitlines()
    try:
        compiled = compile(code, "<your code>", "exec")
    except SyntaxError as err:
        report_syntax_error(err, lines)
        return
    except (ValueError, OverflowError) as err:
        print("I couldn't read that code:", err)
        return

    print("\nNo syntax errors found. Running your program...")
    print("(If it never stops, press the Stop button in Pydroid.)")
    print("-" * 30)
    env = {"__name__": "__main__"}
    try:
        exec(compiled, env)
        print("-" * 30)
        print("Your program finished with no errors.")
    except KeyboardInterrupt:
        print("\n" + "-" * 30)
        print("You stopped the program.")
    except SystemExit:
        print("-" * 30)
        print("Your program ended itself (exit was called).")
    except Exception as exc:
        print("-" * 30)
        report_runtime_error(exc, lines, env)


# ---------- Explain code line by line ----------

CMP_WORDS = {
    ast.Eq: "equals", ast.NotEq: "is not equal to",
    ast.Lt: "is less than", ast.LtE: "is less than or equal to",
    ast.Gt: "is greater than", ast.GtE: "is greater than or equal to",
    ast.In: "is in", ast.NotIn: "is not in",
    ast.Is: "is", ast.IsNot: "is not",
}


class Explainer:
    def __init__(self, source):
        self.source = source
        self.lines = source.splitlines()

    # --- helpers ---
    def src(self, node):
        try:
            seg = ast.get_source_segment(self.source, node)
        except Exception:
            seg = None
        return " ".join((seg or "?").split())

    def emit(self, lineno, text, depth, code=None):
        ind = "  " * depth
        if code is None:
            code = self.lines[lineno - 1].strip() if 1 <= lineno <= len(self.lines) else ""
        room = max(WIDTH - len(ind) - 10, 20)
        code = textwrap.shorten(code, width=room, placeholder="...")
        print(f"{ind}Line {lineno}: {code}")
        print(textwrap.fill(text, width=WIDTH, initial_indent=ind + "   -> ",
                            subsequent_indent=ind + "      "))

    def find_line(self, start, end, words):
        for n in range(start, min(end, len(self.lines)) + 1):
            if n >= 1 and self.lines[n - 1].strip().startswith(words):
                return n
        return None

    def cond_text(self, node):
        if isinstance(node, ast.Compare) and len(node.ops) == 1 \
                and type(node.ops[0]) in CMP_WORDS:
            text = (f"{self.src(node.left)} {CMP_WORDS[type(node.ops[0])]} "
                    f"{self.src(node.comparators[0])}")
            left, right = node.left, node.comparators[0]
            if (isinstance(left, ast.BinOp) and isinstance(left.op, ast.Mod)
                    and isinstance(left.right, ast.Constant) and left.right.value == 2
                    and isinstance(node.ops[0], ast.Eq)
                    and isinstance(right, ast.Constant)):
                if right.value == 0:
                    text += f" ({self.src(left.left)} is even)"
                elif right.value == 1:
                    text += f" ({self.src(left.left)} is odd)"
            return text
        if isinstance(node, ast.BoolOp):
            word = " and " if isinstance(node.op, ast.And) else " or "
            return word.join(self.cond_text(v) for v in node.values)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            return "NOT (" + self.cond_text(node.operand) + ")"
        return self.src(node)

    def call_name(self, node):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            return node.func.id
        return None

    # --- describing statements ---
    def assign_text(self, targets, value):
        names = ", ".join(self.src(t) for t in targets)
        cname = self.call_name(value)
        if cname == "input":
            return f"Asks the user to type something, and stores it (as text) in {names}."
        if cname in ("int", "float") and value.args and self.call_name(value.args[0]) == "input":
            kind = "a whole number" if cname == "int" else "a decimal number"
            return f"Asks the user to type {kind} and stores it in {names}."
        if cname in ("int", "float", "str"):
            return f"Converts {self.src(value.args[0]) if value.args else 'a value'} " \
                   f"using {cname}() and stores the result in {names}."
        if isinstance(value, ast.List):
            return f"Creates a list {self.src(value)} and stores it in {names}."
        if isinstance(value, ast.Dict):
            return f"Creates a dictionary (pairs of key and value) and stores it in {names}."
        if isinstance(value, ast.ListComp):
            return (f"Builds a new list using a list comprehension (a loop written in one "
                    f"line) and stores it in {names}.")
        if isinstance(value, ast.Constant):
            return f"Stores the value {self.src(value)} in the variable {names}."
        if isinstance(value, ast.BinOp):
            return f"Calculates {self.src(value)} and stores the answer in {names}."
        return f"Works out {self.src(value)} and stores the result in {names}."

    def expr_text(self, node):
        value = node.value
        if isinstance(value, ast.Constant) and isinstance(value.value, str):
            return "A piece of text used as a note or description (a docstring)."
        if isinstance(value, ast.Call):
            if self.call_name(value) == "print":
                if any(isinstance(a, ast.JoinedStr) for a in value.args):
                    return ("Prints a message. The {...} parts of the f-string are replaced "
                            "with the values of those variables.")
                return f"Prints {', '.join(self.src(a) for a in value.args) or 'a blank line'} " \
                       f"on the screen."
            if isinstance(value.func, ast.Attribute):
                obj, attr = self.src(value.func.value), value.func.attr
                arg = ", ".join(self.src(a) for a in value.args)
                table = {
                    "append": f"Adds {arg} to the end of the list {obj}.",
                    "remove": f"Removes {arg} from {obj}.",
                    "sort": f"Sorts the list {obj} in order.",
                    "reverse": f"Reverses the order of the list {obj}.",
                    "extend": f"Adds all the items of {arg} to the end of {obj}.",
                    "insert": f"Inserts an item into {obj} at a chosen position.",
                    "pop": f"Removes an item from {obj} (the last one if no position given).",
                    "update": f"Adds or changes entries in {obj}.",
                    "clear": f"Empties {obj}.",
                }
                return table.get(attr, f"Calls the method {attr}() on {obj}.")
            if isinstance(value.func, ast.Name):
                args = ", ".join(self.src(a) for a in value.args)
                return f"Runs (calls) the function {value.func.id}" + \
                       (f" with {args}." if args else " with no inputs.")
        return f"Evaluates {self.src(value)}."

    def for_text(self, node):
        target = self.src(node.target)
        it = node.iter
        if self.call_name(it) == "range":
            a = [self.src(x) for x in it.args]
            if len(a) == 1 and a[0].isdigit():
                last = max(int(a[0]) - 1, 0)
                return (f"Repeats the indented lines {a[0]} times. {target} counts "
                        f"0, 1, 2, ... up to {last}.")
            if len(a) == 1:
                return (f"Repeats the indented lines once for each number from 0 up to "
                        f"({a[0]} minus 1), so {a[0]} times in total. {target} holds the "
                        f"current number.")
            if len(a) == 2:
                return (f"Repeats the indented lines with {target} going from {a[0]} up to "
                        f"{a[1]} minus 1 (the end number is not included).")
            if len(a) == 3:
                return (f"Repeats the indented lines with {target} going from {a[0]} up to "
                        f"{a[1]} minus 1, in steps of {a[2]}.")
        return (f"Goes through every item in {self.src(it)} one at a time, calling each "
                f"one {target}. The indented lines run once per item.")

    # --- walking the code ---
    def walk(self, body, depth=0):
        for node in body:
            self.visit(node, depth)

    def visit(self, node, depth):
        emit = self.emit
        if isinstance(node, ast.Assign):
            emit(node.lineno, self.assign_text(node.targets, node.value), depth)
        elif isinstance(node, ast.AnnAssign) and node.value is not None:
            emit(node.lineno, self.assign_text([node.target], node.value), depth)
        elif isinstance(node, ast.AugAssign):
            target, value = self.src(node.target), self.src(node.value)
            words = {ast.Add: f"Adds {value} to {target}.",
                     ast.Sub: f"Subtracts {value} from {target}.",
                     ast.Mult: f"Multiplies {target} by {value}.",
                     ast.Div: f"Divides {target} by {value}."}
            emit(node.lineno, words.get(type(node.op), f"Updates {target}."), depth)
        elif isinstance(node, ast.Expr):
            emit(node.lineno, self.expr_text(node), depth)
        elif isinstance(node, ast.If):
            self.visit_if(node, depth, "if")
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            emit(node.lineno, self.for_text(node), depth)
            self.walk(node.body, depth + 1)
            self.visit_else(node, depth, "Runs after the loop ends normally (without break).")
        elif isinstance(node, ast.While):
            emit(node.lineno, f"Keeps repeating the indented lines as long as "
                              f"{self.cond_text(node.test)}.", depth)
            self.walk(node.body, depth + 1)
            self.visit_else(node, depth, "Runs after the loop ends normally (without break).")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            a = node.args
            names = [x.arg for x in a.posonlyargs + a.args + a.kwonlyargs]
            inputs = f"takes these inputs: {', '.join(names)}" if names else "takes no inputs"
            emit(node.lineno, f"Defines a function named {node.name} that {inputs}. "
                              f"The indented lines are its body and only run when the "
                              f"function is called.", depth)
            self.walk(node.body, depth + 1)
        elif isinstance(node, ast.ClassDef):
            emit(node.lineno, f"Defines a class named {node.name}: a blueprint for making "
                              f"objects.", depth)
            self.walk(node.body, depth + 1)
        elif isinstance(node, ast.Return):
            if node.value is None:
                emit(node.lineno, "Ends the function and gives back nothing.", depth)
            else:
                emit(node.lineno, f"Ends the function and sends {self.src(node.value)} "
                                  f"back to the code that called it.", depth)
        elif isinstance(node, ast.Import):
            libs = ", ".join(a.name for a in node.names)
            emit(node.lineno, f"Loads the library {libs} so you can use its tools.", depth)
        elif isinstance(node, ast.ImportFrom):
            names = ", ".join(a.name for a in node.names)
            emit(node.lineno, f"Loads {names} from the library {node.module}.", depth)
        elif isinstance(node, ast.Try):
            self.visit_try(node, depth)
        elif isinstance(node, (ast.With, ast.AsyncWith)):
            items = ", ".join(self.src(i.context_expr) for i in node.items)
            emit(node.lineno, f"Uses {items} for the indented lines, and cleans up "
                              f"(for example closes a file) automatically afterwards.", depth)
            self.walk(node.body, depth + 1)
        elif isinstance(node, ast.Break):
            emit(node.lineno, "Stops the loop immediately.", depth)
        elif isinstance(node, ast.Continue):
            emit(node.lineno, "Skips the rest of this round and jumps to the next one.", depth)
        elif isinstance(node, ast.Pass):
            emit(node.lineno, "Does nothing. It's a placeholder.", depth)
        elif isinstance(node, ast.Raise):
            emit(node.lineno, "Creates an error on purpose.", depth)
        elif isinstance(node, ast.Assert):
            emit(node.lineno, f"Checks that {self.cond_text(node.test)}. "
                              f"If not, the program stops with an error.", depth)
        elif isinstance(node, ast.Global):
            emit(node.lineno, f"Lets this function change the outside variable(s): "
                              f"{', '.join(node.names)}.", depth)
        elif isinstance(node, ast.Delete):
            emit(node.lineno, "Deletes the named item(s).", depth)
        else:
            emit(node.lineno, "Runs this line.", depth)

    def visit_if(self, node, depth, kind):
        cond = self.cond_text(node.test)
        if kind == "if":
            text = f"Checks whether {cond}. The indented lines below run only if it is true."
        else:
            text = (f"Otherwise, checks whether {cond}. The indented lines below run only "
                    f"if it is true.")
        self.emit(node.lineno, text, depth)
        self.walk(node.body, depth + 1)
        if node.orelse:
            first = node.orelse[0]
            is_elif = (len(node.orelse) == 1 and isinstance(first, ast.If)
                       and 1 <= first.lineno <= len(self.lines)
                       and self.lines[first.lineno - 1].lstrip().startswith("elif"))
            if is_elif:
                self.visit_if(first, depth, "elif")
            else:
                ln = self.find_line(node.body[-1].end_lineno + 1, first.lineno, ("else",))
                self.emit(ln or first.lineno,
                          "Runs when none of the checks above were true.", depth,
                          code="else:")
                self.walk(node.orelse, depth + 1)

    def visit_else(self, node, depth, text):
        if node.orelse:
            ln = self.find_line(node.body[-1].end_lineno + 1, node.orelse[0].lineno, ("else",))
            self.emit(ln or node.orelse[0].lineno, text, depth, code="else:")
            self.walk(node.orelse, depth + 1)

    def visit_try(self, node, depth):
        self.emit(node.lineno, "Tries to run the indented lines. If an error happens, "
                               "Python jumps to the matching except part instead of "
                               "crashing.", depth)
        self.walk(node.body, depth + 1)
        for h in node.handlers:
            what = "any error" if h.type is None else self.src(h.type)
            saved = f" (the error is saved as {h.name})" if h.name else ""
            self.emit(h.lineno, f"Runs only if {what} happens{saved}.", depth)
            self.walk(h.body, depth + 1)
        ends = ([n.end_lineno for n in node.body]
                + [n.end_lineno for h in node.handlers for n in h.body]
                + [n.end_lineno for n in node.orelse])
        if node.orelse:
            ln = self.find_line(max(ends[:len(ends) - len(node.orelse)]) + 1,
                                node.orelse[0].lineno, ("else",))
            self.emit(ln or node.orelse[0].lineno, "Runs only if no error happened.",
                      depth, code="else:")
            self.walk(node.orelse, depth + 1)
        if node.finalbody:
            ln = self.find_line(max(ends) + 1, node.finalbody[0].lineno, ("finally",))
            self.emit(ln or node.finalbody[0].lineno,
                      "Always runs at the end, whether or not there was an error.",
                      depth, code="finally:")
            self.walk(node.finalbody, depth + 1)

    def summary(self, tree):
        funcs = [n.name for n in ast.walk(tree)
                 if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
                 and not n.name.startswith("__")]
        called = set()
        for n in ast.walk(tree):
            if isinstance(n, ast.Call):
                if isinstance(n.func, ast.Name):
                    called.add(n.func.id)
                elif isinstance(n.func, ast.Attribute):
                    called.add(n.func.attr)
        unused = [f for f in funcs if f not in called]
        print("\n--- SUMMARY ---")
        print(f"Lines of code: {len(self.lines)}")
        if funcs:
            print("Functions defined:", ", ".join(funcs))
        for f in unused:
            say(f"Tip: you defined {f}() but never call it, so its code never runs.")
        if not unused:
            print("Nothing odd spotted.")


def explain_code(code):
    try:
        tree = ast.parse(code)
    except SyntaxError as err:
        print("\nI can't explain this yet because it has a syntax error:")
        report_syntax_error(err, code.splitlines())
        return
    print("\n--- LINE BY LINE ---")
    ex = Explainer(code)
    ex.walk(tree.body, 0)
    ex.summary(tree)


# ---------- Look up an error ----------

def lookup_error():
    print("\nType or paste an error, like:")
    print("   IndexError: list index out of range")
    text = input("> ").strip()
    if not text:
        print("You didn't type anything.")
        return
    lowered = text.lower()
    m = re.search(r"\b([A-Za-z]+(?:Error|Interrupt|Iteration))\b", text)
    name = m.group(1) if m else None

    matches = []
    for entry in ERRORS:
        ename, key = entry[0], entry[1]
        if name and ename.lower() == name.lower() and (not key or key in lowered):
            matches.append(entry)
        elif not name and key and key in lowered:
            matches.append(entry)
    if not matches:
        print()
        say("I don't know that one yet. Try option 1 to run your code, or check the "
            "last line of the error: it names the problem.")
        return
    best = max(matches, key=rank)
    print(f"\n{best[0]}")
    print("What it means:")
    say(best[2], 2)
    print("How to fix it:")
    say(best[3], 2)


# ---------- Quick reference ----------

REFERENCE = [
    ("Print and input", [
        'print("Hello")           # show text',
        'name = input("Name? ")   # always gives text',
        'age = int(input("Age? "))  # text -> whole number',
        'print("Hi", name)        # several things at once',
        'print(f"{name} is {age}")  # f-string: fill in values',
    ]),
    ("Variables and types", [
        'x = 5        # int (whole number)',
        'y = 2.5      # float (decimal)',
        's = "hi"     # str (text)',
        'ok = True    # bool (True or False)',
        'type(x)      # shows the type',
        'int("7")  float("2.5")  str(9)   # convert',
    ]),
    ("Text (strings)", [
        'len(s)             # number of characters',
        's.upper()  s.lower()  s.strip()',
        's.replace("a", "b")',
        's.split(" ")       # text -> list of words',
        's[0]  s[-1]        # first and last character',
        's[1:3]             # a slice',
        '"ab" + "cd"   "ab" * 3   "a" in s',
    ]),
    ("If / elif / else", [
        'if age >= 18:',
        '    print("adult")',
        'elif age >= 13:',
        '    print("teen")',
        'else:',
        '    print("child")',
        '',
        '== equal   != not equal   and   or   not',
    ]),
    ("Loops", [
        'for i in range(5):      # 0, 1, 2, 3, 4',
        '    print(i)',
        'for item in my_list:',
        '    print(item)',
        'while x < 10:',
        '    x += 1',
        '',
        'break = stop the loop',
        'continue = skip to the next round',
    ]),
    ("Lists", [
        'nums = [3, 1, 2]',
        'nums.append(4)    # add to the end',
        'nums.remove(1)    # remove a value',
        'nums.sort()       # put in order',
        'len(nums)   nums[0]   nums[-1]',
        'sum(nums)   max(nums)   min(nums)',
        '[n * 2 for n in nums]   # list comprehension',
    ]),
    ("Dictionaries", [
        'd = {"name": "Sam", "age": 15}',
        'd["name"]            # get a value',
        'd["city"] = "Leeds"  # add or change',
        'd.get("zip", 0)      # safe get with a default',
        '"age" in d           # is the key there?',
        'for k, v in d.items():',
        '    print(k, v)',
    ]),
    ("Functions", [
        'def add(a, b):',
        '    return a + b',
        '',
        'result = add(2, 3)     # result is 5',
        '',
        'def greet(name="friend"):   # default value',
        '    print("Hi", name)',
    ]),
    ("try / except", [
        'try:',
        '    n = int(input("Number: "))',
        'except ValueError:',
        '    print("That was not a number")',
    ]),
    ("Common beginner mistakes", [
        '= stores a value, == compares',
        'Forgetting the : after if / for / while / def',
        'Wrong indentation (use 4 spaces)',
        'input() gives text: use int() for numbers',
        'List positions start at 0, not 1',
        'Writing add instead of add() to run a function',
        'Mixing tabs and spaces',
    ]),
]


def quick_reference():
    while True:
        print("\n--- PYTHON QUICK REFERENCE ---")
        for i, (title, _) in enumerate(REFERENCE, 1):
            print(f"{i}. {title}")
        print("0. Back")
        choice = input("Choose: ").strip()
        if choice == "0":
            return
        if choice.isdigit() and 1 <= int(choice) <= len(REFERENCE):
            title, body = REFERENCE[int(choice) - 1]
            print(f"\n=== {title} ===")
            for line in body:
                print("  " + line)
        else:
            print("Please pick a number from the menu.")


# ---------- Coding menu ----------

def run_my_code():
    code = read_code()
    if not code.strip():
        print("You didn't enter any code.")
        return
    run_code(code)


def explain_my_code():
    code = read_code()
    if not code.strip():
        print("You didn't enter any code.")
        return
    explain_code(code)


def coding_menu():
    actions = {
        "1": ("Run my code and explain any errors", run_my_code),
        "2": ("Explain my code line by line", explain_my_code),
        "3": ("Look up an error message", lookup_error),
        "4": ("Python quick reference", quick_reference),
    }
    while True:
        print("\n--- CODING ---")
        for key, (label, _) in actions.items():
            print(f"{key}. {label}")
        print("0. Back")
        choice = input("Choose: ").strip()
        if choice == "0":
            return
        if choice in actions:
            try:
                actions[choice][1]()
            except (KeyboardInterrupt, EOFError):
                raise
            except Exception as err:
                print("\nSomething went wrong inside Omniscribe:", err)
        else:
            print("Please pick a number from the menu.")


# ---------------------------------------------------------------
# WRITING HELPER
# ---------------------------------------------------------------

# Common misspellings (wrong spelling -> correct spelling)
MISSPELLINGS = {
    "accomodate": "accommodate", "acheive": "achieve", "accross": "across",
    "adress": "address", "agressive": "aggressive", "alot": "a lot",
    "apparant": "apparent", "arguement": "argument", "becuase": "because",
    "becasue": "because", "beacuse": "because", "begining": "beginning",
    "beleive": "believe", "beleived": "believed", "buisness": "business",
    "bussiness": "business", "calender": "calendar", "cemetary": "cemetery",
    "collegue": "colleague", "comming": "coming", "commited": "committed",
    "completly": "completely", "concious": "conscious", "definately": "definitely",
    "definatly": "definitely", "definitly": "definitely", "definate": "definite",
    "diffrent": "different", "dissapear": "disappear", "dissapoint": "disappoint",
    "embarass": "embarrass", "enviroment": "environment", "everthing": "everything",
    "exagerate": "exaggerate", "existance": "existence", "experiance": "experience",
    "finaly": "finally", "foriegn": "foreign", "fourty": "forty",
    "freind": "friend", "goverment": "government", "grammer": "grammar",
    "gratefull": "grateful", "guarentee": "guarantee", "gaurd": "guard",
    "happend": "happened", "harrass": "harass", "hieght": "height",
    "immediatly": "immediately", "independant": "independent", "infact": "in fact",
    "intresting": "interesting", "knowlege": "knowledge", "lenght": "length",
    "libary": "library", "lisence": "license", "maintainance": "maintenance",
    "maintenence": "maintenance", "managment": "management", "millenium": "millennium",
    "mischievious": "mischievous", "mispell": "misspell", "neccessary": "necessary",
    "necesary": "necessary", "nieghbor": "neighbor", "noticable": "noticeable",
    "occassion": "occasion", "occured": "occurred", "occurence": "occurrence",
    "occuring": "occurring", "ofcourse": "of course", "peice": "piece",
    "persistant": "persistent", "posession": "possession", "prefered": "preferred",
    "privelege": "privilege", "probaly": "probably", "proffesional": "professional",
    "profesional": "professional", "pronounciation": "pronunciation",
    "publically": "publicly", "questionaire": "questionnaire", "realy": "really",
    "recieve": "receive", "recieved": "received", "recieving": "receiving",
    "reccomend": "recommend", "recomend": "recommend", "refered": "referred",
    "relevent": "relevant", "religous": "religious", "remeber": "remember",
    "resistence": "resistance", "restaraunt": "restaurant", "rythm": "rhythm",
    "sentance": "sentence", "seperate": "separate", "seperated": "separated",
    "seperately": "separately", "sieze": "seize", "similiar": "similar",
    "speach": "speech", "strenght": "strength", "succesful": "successful",
    "sucess": "success", "supercede": "supersede", "suprise": "surprise",
    "teh": "the", "adn": "and", "tendancy": "tendency", "thankyou": "thank you",
    "thier": "their", "threshhold": "threshold", "tomorow": "tomorrow",
    "tommorow": "tomorrow", "tommorrow": "tomorrow", "tounge": "tongue",
    "truely": "truly", "twelth": "twelfth", "unforseen": "unforeseen",
    "untill": "until", "vaccuum": "vacuum", "wensday": "Wednesday",
    "wendsday": "Wednesday", "wich": "which", "wierd": "weird",
    "writting": "writing",
}

# Words people mix up
CONFUSABLES = {
    "affect": "affect = to change something (it affected me). effect = the result (a big effect).",
    "effect": "effect = the result (a big effect). affect = to change something (it affected me).",
    "accept": "accept = to receive or agree. except = leaving out (everyone except me).",
    "except": "except = leaving out (everyone except me). accept = to receive or agree.",
    "advice": "advice (noun) = a suggestion. advise (verb) = to give a suggestion.",
    "advise": "advise (verb) = to give a suggestion. advice (noun) = a suggestion.",
    "lose": "lose = to misplace or not win. loose = not tight.",
    "loose": "loose = not tight. lose = to misplace or not win.",
    "then": "then = at that time / next. than = used to compare (bigger than).",
    "than": "than = used to compare (bigger than). then = at that time / next.",
    "their": "their = belongs to them. there = a place (over there). they're = they are.",
    "there": "there = a place (over there). their = belongs to them. they're = they are.",
    "they're": "they're = they are. their = belongs to them. there = a place.",
    "your": "your = belongs to you. you're = you are.",
    "you're": "you're = you are. your = belongs to you.",
    "its": "its = belongs to it (the dog wagged its tail). it's = it is / it has.",
    "it's": "it's = it is / it has. its = belongs to it (the dog wagged its tail).",
    "to": "to = towards (go to school). too = also / more than needed. two = the number 2.",
    "too": "too = also / more than needed. to = towards. two = the number 2.",
    "whose": "whose = belongs to who (whose book?). who's = who is / who has.",
    "who's": "who's = who is / who has. whose = belongs to who (whose book?).",
    "weather": "weather = rain, sun, wind. whether = if (I don't know whether to go).",
    "whether": "whether = if (I don't know whether to go). weather = rain, sun, wind.",
    "quiet": "quiet = not noisy. quite = fairly / very.",
    "quite": "quite = fairly / very. quiet = not noisy.",
    "principal": "principal = head of a school, or main. principle = a rule or belief.",
    "principle": "principle = a rule or belief. principal = head of a school, or main.",
    "breath": "breath (noun) = air you take in. breathe (verb) = to take in air.",
    "breathe": "breathe (verb) = to take in air. breath (noun) = air you take in.",
    "passed": "passed = went by / succeeded (verb). past = earlier time (in the past).",
    "past": "past = earlier time. passed = went by / succeeded (she passed the test).",
    "complement": "complement = goes well with. compliment = a kind comment.",
    "compliment": "compliment = a kind comment. complement = goes well with.",
    "stationary": "stationary = not moving. stationery = pens and paper.",
    "stationery": "stationery = pens and paper. stationary = not moving.",
    "choose": "choose = to pick (now). chose = picked (past).",
    "chose": "chose = picked (past). choose = to pick (now).",
    "desert": "desert = dry land. dessert = a sweet course after a meal.",
    "dessert": "dessert = a sweet course after a meal. desert = dry land.",
}

STOPWORDS = set("""a about after all also am an and any are as at be because been before being but
by can could did do does doing down for from had has have he her here him his how i if in into is it
its just me more most my no not of on one only or other our out over she so some such than that the
their them then there these they this those through to too up us very was we were what when which
while who will with would you your""".split())

WEAK_WORDS = {"very", "really", "just", "quite", "basically", "literally", "actually",
              "totally", "extremely", "honestly", "simply", "stuff"}

IRREGULAR_PARTICIPLES = ("done|made|given|taken|seen|written|broken|chosen|known|shown|found|"
                         "built|held|kept|left|lost|paid|sold|told|brought|caught|taught|"
                         "begun|driven|eaten|forgotten|hidden|stolen|thrown|worn|won")
NOT_PASSIVE = {"hundred", "indeed", "speed", "proceed", "succeed", "exceed", "need", "feed",
               "seed", "breed", "bleed", "weed", "greed", "excited", "tired", "worried",
               "bored", "interested", "surprised", "scared", "pleased", "confused",
               "annoyed", "concerned", "married", "relaxed", "shocked", "disappointed",
               "embarrassed", "determined", "prepared", "supposed", "used"}
PASSIVE_RE = re.compile(r"\b(?:is|are|was|were|be|been|being)\s+(?:\w+ly\s+)?"
                        r"(\w{3,}ed|" + IRREGULAR_PARTICIPLES + r")\b", re.I)

A_OK = {"one", "once", "user", "users", "use", "used", "useful", "usual", "usually",
        "unit", "united", "uniform", "union", "unique", "universal", "university",
        "universe", "european", "euro", "ubiquitous", "utensil", "utility", "utopia",
        "unicorn", "unanimous", "uranium", "eulogy", "ukulele", "ewe"}
AN_OK = {"hour", "hours", "honest", "honesty", "honor", "honour", "honorable",
         "honourable", "heir", "heiress", "heirloom"}

GRAMMAR_RULES = [
    (r"\b(?:could|would|should|must|might)\s+of\b",
     "Use 'have', not 'of' (could have, should have)."),
    (r"\byour\s+welcome\b", "Write 'you're welcome' (you are welcome)."),
    (r"\bits'", "'its'' isn't a word. Use its (belongs to it) or it's (it is)."),
    (r"\bits\s+(?:a|an|not|been|going|ok|okay|only|also)\b",
     "Check: 'it's' (it is / it has) may be needed here."),
    (r"\btheir\s+(?:is|are|was|were)\b",
     "Check: 'there is/are' (existing) rather than 'their' (belongs to them)."),
    (r"\btheir\s+(?:going|coming|doing|being|not|here)\b",
     "Check: 'they're' (they are) rather than 'their'."),
    (r"\bthere\s+(?:car|house|book|friend|family|own|idea|school|teacher|parents)\b",
     "Check: 'their' (belongs to them) rather than 'there'."),
    (r"\byou're\s+(?:own|name|car|house|book|phone|homework)\b",
     "Check: 'your' (belongs to you) rather than 'you're'."),
    (r"\b(?:better|worse|more|less|bigger|smaller|faster|slower|higher|lower|older|"
     r"younger|greater|taller|easier|harder)\s+then\b",
     "Use 'than' when comparing (better than)."),
    (r"\bsuppose\s+to\b", "Write 'supposed to'."),
    (r"\buse\s+to\b", "Check: 'used to' (a past habit)."),
    (r"\birregardless\b", "Use 'regardless' (irregardless is not standard)."),
    (r"\b(?:don't|doesn't|didn't|can't|won't|haven't|hasn't)\s+"
     r"(?:have|do|did|know|get|want|see|need|say)\s+(?:no|nothing|nobody|nowhere)\b",
     "Double negative: use 'any' or 'anything' instead (I don't have any)."),
    (r"\bless\s+(?:people|things|students|items|friends|mistakes|words|books)\b",
     "Use 'fewer' for things you can count."),
    (r"\bme\s+and\s+\w+\s+(?:went|are|were|have|had|did|do|can|will)\b",
     "Try '[name] and I' when it's the one doing the action."),
    (r"\bloose\s+(?:weight|money|time|my|your|his|her|the game|the match)\b",
     "Check: 'lose' (to misplace or not win) rather than 'loose' (not tight)."),
]
GRAMMAR_COMPILED = [(re.compile(pat, re.I), tip) for pat, tip in GRAMMAR_RULES]

WORD_RE = re.compile(r"[A-Za-z0-9]+(?:['-][A-Za-z0-9]+)*")
ABBREVIATIONS = ["e.g.", "i.e.", "etc.", "vs.", "Mr.", "Mrs.", "Ms.", "Dr.", "Prof.", "St."]


def normalise_quotes(text):
    return (text.replace("\u2019", "'").replace("\u2018", "'")
                .replace("\u201c", '"').replace("\u201d", '"'))


def split_sentences(text):
    t = " ".join(text.split())
    for a in ABBREVIATIONS:
        t = t.replace(a, a.replace(".", "\u2024"))
    parts = re.split(r"(?<=[.!?])\s+|(?<=[.!?][\"')\]])\s+", t)
    return [p.replace("\u2024", ".").strip() for p in parts if p.strip()]


def count_syllables(word):
    w = re.sub(r"[^a-z]", "", word.lower())
    if not w:
        return 0
    if len(w) <= 3:
        return 1
    w = re.sub(r"(?:[^laeiouy]es|ed|[^laeiouy]e)$", "", w)
    w = re.sub(r"^y", "", w)
    return max(1, len(re.findall(r"[aeiouy]{1,2}", w)))


def reading_label(score):
    if score >= 90:
        return "very easy"
    if score >= 80:
        return "easy"
    if score >= 70:
        return "fairly easy"
    if score >= 60:
        return "plain English"
    if score >= 50:
        return "fairly difficult"
    if score >= 30:
        return "difficult"
    return "very difficult"


def ctx(text, m, pad=18):
    s = max(0, m.start() - pad)
    e = min(len(text), m.end() + pad)
    before = text[s:m.start()].replace("\n", " ")
    hit = m.group(0).replace("\n", " ")
    after = text[m.end():e].replace("\n", " ")
    return ("..." if s > 0 else "") + before + "[" + hit + "]" + after + \
           ("..." if e < len(text) else "")


def read_text():
    print("\nType or paste your writing. Press Enter after each line.")
    print("Leave a blank line between paragraphs.")
    print("When you're finished, type DONE and press Enter.")
    print("(Or type FILE first to load a .txt file from your phone.)")
    lines = []
    blanks = 0
    while True:
        line = input("text> " if not lines else "  ...> ")
        word = line.strip().strip(".!").lower()
        if word in ("done", "end", "finish"):
            break
        if word == "file" and not lines:
            path = input("File path: ").strip().strip("'\"")
            with open(path, encoding="utf-8") as f:
                return f.read()
        if line.strip() == "":
            blanks += 1
            if blanks >= 3 and lines:   # three empty lines in a row also finishes
                break
        else:
            blanks = 0
        lines.append(line)
    text = "\n".join(lines).strip()
    n = len(WORD_RE.findall(text))
    print(f"Got {n} word{'s' if n != 1 else ''}.")
    return text


def check_writing():
    text = normalise_quotes(read_text())
    if not text.strip():
        print("You didn't enter any text.")
        return
    words = WORD_RE.findall(text)
    sentences = split_sentences(text)
    paragraphs = [p for p in re.split(r"\n\s*\n", text) if p.strip()]
    wc = len(words)
    if wc == 0:
        print("I couldn't find any words in that.")
        return

    # ---------- Stats ----------
    sentence_lengths = [len(WORD_RE.findall(s)) for s in sentences]
    avg = wc / max(len(sentences), 1)
    secs = int(round(wc / 200 * 60))
    print("\n--- STATS ---")
    print(f"Words: {wc}")
    print(f"Characters: {len(text)} ({len(text.replace(' ', '').replace(chr(10), ''))}"
          f" without spaces)")
    print(f"Sentences: {len(sentences)}    Paragraphs: {len(paragraphs)}")
    print(f"Average sentence: {avg:.0f} words")
    print(f"Reading time: about {secs // 60} min {secs % 60} sec")

    syl = sum(count_syllables(w) for w in words)
    fre = 206.835 - 1.015 * avg - 84.6 * (syl / wc)
    grade = 0.39 * avg + 11.8 * (syl / wc) - 15.59
    fre_shown = max(0, min(100, fre))
    if len(sentences) >= 2 and wc >= 20:
        print(f"Readability: {fre_shown:.0f}/100 ({reading_label(fre)}),")
        print(f"   about school grade {max(grade, 0):.0f}")
    else:
        print("Readability: too short for a reliable score.")

    counts = Counter(w.lower() for w in words
                     if len(w) > 3 and w.lower() not in STOPWORDS and not w.isdigit())
    top = [f"{w} ({n})" for w, n in counts.most_common(5) if n >= 2]
    if top:
        print("Most used words:", ", ".join(top))

    # ---------- Things to check ----------
    issues = []

    # Spelling
    seen = set()
    for w in words:
        lw = w.lower()
        if lw in MISSPELLINGS and lw not in seen:
            seen.add(lw)
            issues.append(f'Spelling: "{w}" should be "{MISSPELLINGS[lw]}".')

    # Grammar patterns
    for regex, tip in GRAMMAR_COMPILED:
        for m in list(regex.finditer(text))[:2]:
            issues.append(f'"{ctx(text, m)}"  ->  {tip}')

    # a / an
    for m in re.finditer(r"\b(an?)\s+([A-Za-z][A-Za-z'-]*)", text, re.I):
        article, nxt = m.group(1), m.group(2)
        low = nxt.lower()
        if nxt.isupper() and len(nxt) > 1:
            continue
        if article.lower() == "a" and low[0] in "aeiou" and low not in A_OK:
            issues.append(f'"{ctx(text, m)}"  ->  Use "an" before a vowel sound (an {nxt}).')
        elif article.lower() == "an" and low[0] not in "aeiouxh" and low not in AN_OK:
            issues.append(f'"{ctx(text, m)}"  ->  Use "a" before a consonant sound (a {nxt}).')

    # Repeated words
    for m in list(re.finditer(r"\b([A-Za-z']+)\s+\1\b", text, re.I)):
        if m.group(1).lower() in ("had", "that"):
            continue
        issues.append(f'"{ctx(text, m)}"  ->  Repeated word.')
        if len(issues) > 60:
            break

    # Spacing and punctuation
    for regex, tip in [
        (r"\S {2,}\S", "Double space. One space is enough."),
        (r"\w\s+[,;!?]", "No space before , ; ! or ?"),
        (r"[,;:!?][A-Za-z]", "Add a space after the punctuation."),
        (r"\b[a-z]{2,}\.[A-Z][a-z]", "Add a space after the full stop."),
        (r"[!?]{2,}", "One ! or ? is enough in most writing."),
        (r"(?<![A-Za-z'(])i(?![A-Za-z')])", "Write the word I as a capital letter."),
    ]:
        for m in list(re.finditer(regex, text))[:2]:
            issues.append(f'"{ctx(text, m)}"  ->  {tip}')

    # Capital letters and endings
    for s in sentences:
        stripped = s.lstrip("\"'([ ")
        if stripped and stripped[0].isalpha() and stripped[0].islower():
            issues.append(f'"{textwrap.shorten(s, 40, placeholder="...")}"  ->  '
                          f'Start sentences with a capital letter.')
            break
    if sentences and sentences[-1][-1] not in ".!?\"')":
        issues.append("The last sentence doesn't end with . ! or ?")

    # Style
    for s, n in zip(sentences, sentence_lengths):
        if n > 30:
            issues.append(f'Long sentence ({n} words): "{" ".join(s.split()[:6])}..."'
                          f'  ->  Try splitting it in two.')
    passives = list(PASSIVE_RE.finditer(text))
    passives = [m for m in passives if m.group(1).lower() not in NOT_PASSIVE]
    for m in passives[:3]:
        issues.append(f'"{ctx(text, m)}"  ->  Maybe passive voice. Say who does the '
                      f'action if you can.')
    weak = Counter(w.lower() for w in words if w.lower() in WEAK_WORDS)
    if weak:
        listing = ", ".join(f"{w} ({n})" for w, n in weak.most_common(4))
        issues.append(f"Words that add little: {listing}  ->  Try cutting them or "
                      f"choosing a stronger word.")
    starters = Counter(s.split()[0].lower().strip("\"'(") for s in sentences if s.split())
    if len(sentences) >= 4:
        word, n = starters.most_common(1)[0]
        if n >= 3 and n / len(sentences) >= 0.3:
            issues.append(f'{n} sentences start with "{word}"  ->  Vary how you begin sentences.')
    if len(sentences) >= 2 and wc >= 20 and grade > 12:
        issues.append("Hard to read  ->  Shorter sentences and simpler words will help.")

    print("\n--- THINGS TO CHECK ---")
    if not issues:
        print("No problems spotted.")
        say("(I only look for common slips, so still read it through yourself.)")
        return
    print(f"Found {len(issues)} thing{'s' if len(issues) != 1 else ''} to look at:")
    for item in issues[:15]:
        say(item, 0, "- ")
    if len(issues) > 15:
        print(f"(+{len(issues) - 15} more)")
    print()
    say("I check common slips only: I'm not a full grammar checker, and some flags "
        "may be fine in context.")


# ---------- Spell-check one word ----------

def check_word():
    word = input("\nType a word to check: ").strip().lower().strip(".,!?")
    if not word:
        print("You didn't type anything.")
        return
    if word in MISSPELLINGS:
        print(f'\n"{word}" is a common misspelling.')
        print(f"Correct spelling: {MISSPELLINGS[word]}")
        return
    shown = False
    if word in CONFUSABLES:
        print("\nPeople often mix this word up:")
        say(CONFUSABLES[word], 2)
        shown = True
    known = sorted(set(MISSPELLINGS) | set(MISSPELLINGS.values()))
    close = []
    for c in difflib.get_close_matches(word, known, n=4, cutoff=0.8):
        fixed = MISSPELLINGS.get(c, c)
        if fixed != word and fixed not in close:
            close.append(fixed)
    if close:
        print("\nDid you mean:", ", ".join(close) + "?")
        shown = True
    if not shown:
        print("\nThat isn't one of the common misspellings I know.")
        say("I only know a few hundred tricky words (not a full dictionary), so I can't "
            "say for sure it's right. If you're unsure, check a dictionary.")


# ---------- Better words and linking words ----------

SWAPS = {
    "good": ["great", "excellent", "fine", "pleasant", "valuable", "skilled"],
    "bad": ["poor", "terrible", "awful", "harmful", "unpleasant", "weak"],
    "big": ["large", "huge", "enormous", "major", "significant", "vast"],
    "small": ["little", "tiny", "minor", "slight", "compact", "modest"],
    "nice": ["kind", "pleasant", "friendly", "delightful", "lovely", "charming"],
    "said": ["replied", "explained", "stated", "mentioned", "whispered", "shouted"],
    "very": ["extremely", "highly", "truly", "deeply", "remarkably"],
    "really": ["truly", "genuinely", "especially", "particularly"],
    "important": ["essential", "vital", "crucial", "key", "significant"],
    "get": ["receive", "obtain", "gain", "earn", "fetch", "become"],
    "got": ["received", "obtained", "gained", "earned", "became"],
    "thing": ["item", "object", "matter", "issue", "idea", "detail"],
    "things": ["items", "objects", "matters", "issues", "ideas", "details"],
    "show": ["demonstrate", "reveal", "display", "illustrate", "indicate"],
    "make": ["create", "build", "produce", "form", "cause"],
    "help": ["assist", "support", "aid", "guide", "benefit"],
    "use": ["apply", "employ", "operate", "utilise"],
    "happy": ["glad", "cheerful", "delighted", "pleased", "content", "joyful"],
    "sad": ["unhappy", "gloomy", "miserable", "upset", "heartbroken"],
    "angry": ["furious", "annoyed", "irritated", "outraged", "cross"],
    "interesting": ["fascinating", "engaging", "intriguing", "absorbing"],
    "easy": ["simple", "straightforward", "effortless", "painless"],
    "hard": ["difficult", "challenging", "tough", "demanding", "complex"],
    "fast": ["quick", "rapid", "swift", "speedy", "brisk"],
    "slow": ["gradual", "sluggish", "leisurely", "unhurried"],
    "old": ["ancient", "aged", "elderly", "traditional", "outdated"],
    "new": ["modern", "fresh", "recent", "original", "innovative"],
    "think": ["believe", "consider", "feel", "suppose", "reckon"],
    "look": ["glance", "stare", "gaze", "examine", "observe"],
    "walk": ["stroll", "stride", "wander", "march", "pace"],
    "run": ["sprint", "dash", "jog", "race", "hurry"],
    "like": ["enjoy", "appreciate", "admire", "prefer"],
    "love": ["adore", "treasure", "cherish", "be devoted to"],
    "hate": ["dislike", "despise", "detest", "can't stand"],
    "funny": ["amusing", "hilarious", "comical", "entertaining"],
    "beautiful": ["gorgeous", "stunning", "lovely", "attractive"],
    "smart": ["clever", "intelligent", "bright", "sharp", "wise"],
    "tired": ["exhausted", "weary", "drained", "worn out"],
    "scared": ["afraid", "frightened", "terrified", "anxious"],
    "tell": ["inform", "explain", "notify", "advise", "reveal"],
    "ask": ["enquire", "request", "question", "inquire"],
    "start": ["begin", "launch", "commence", "kick off"],
    "end": ["finish", "conclude", "complete", "wrap up"],
    "buy": ["purchase", "acquire", "order", "invest in"],
    "lots of": ["many", "plenty of", "numerous", "a great deal of"],
    "a lot of": ["many", "plenty of", "numerous", "a great deal of"],
}

LINKING_WORDS = [
    ("Adding a point", ["also", "in addition", "furthermore", "moreover", "as well as"]),
    ("Showing contrast", ["however", "but", "although", "on the other hand",
                          "whereas", "despite this"]),
    ("Giving a reason or result", ["because", "since", "as a result", "therefore",
                                   "consequently", "so"]),
    ("Giving an example", ["for example", "for instance", "such as", "in particular"]),
    ("Putting things in order", ["first", "next", "then", "after that", "finally"]),
    ("Emphasising", ["indeed", "in fact", "above all", "clearly", "importantly"]),
    ("Concluding", ["in conclusion", "to sum up", "overall", "in short", "ultimately"]),
]


def better_words():
    word = input("\nType an overused word (like good, said, very): ").strip().lower()
    if not word:
        print("You didn't type anything.")
        return
    key = word if word in SWAPS else None
    if key is None:
        close = difflib.get_close_matches(word, list(SWAPS), n=1, cutoff=0.6)
        key = close[0] if close else None
    if key is None:
        print(f'\nI don\'t have "{word}" in my small list.')
        say("Words I know: " + ", ".join(sorted(k for k in SWAPS if " " not in k)))
        return
    print(f'\nInstead of "{key}", try:')
    for alt in SWAPS[key]:
        print("   -", alt)
    say("Pick the one that fits your meaning. They are not all exact matches.")


def linking_words():
    print("\n--- LINKING WORDS ---")
    for purpose, words in LINKING_WORDS:
        print(f"\n{purpose}:")
        say(", ".join(words), 2)


# ---------- Planners ----------

def ask(prompt, default="[...]"):
    answer = input(prompt).strip()
    return answer if answer else default


def trim(text):
    return text.strip().rstrip(".!?")


def essay_plan():
    print("\nLet's plan your essay. Short answers are fine.")
    topic = ask("Essay topic or question: ")
    thesis = ask("Your main answer or argument (one sentence): ")
    points = []
    for n in (1, 2, 3):
        point = ask(f"Main point {n}: ")
        evidence = ask(f"   Evidence or example for point {n}: ")
        points.append((point, evidence))
    print("\n=== YOUR ESSAY PLAN ===")
    say(f"Topic: {topic}")
    print("\nINTRODUCTION")
    say("Hook: an interesting fact, question or statement about the topic.", 2, "- ")
    say("Background: a sentence or two explaining the topic.", 2, "- ")
    say(f"Thesis: {thesis}", 2, "- ")
    for n, (point, evidence) in enumerate(points, 1):
        print(f"\nBODY PARAGRAPH {n}")
        say(f"Point: {point}", 2, "- ")
        say(f"Evidence: {evidence}", 2, "- ")
        say("Explain: why this evidence proves your point.", 2, "- ")
        say("Link: connect back to your thesis.", 2, "- ")
    print("\nCONCLUSION")
    say("Restate your thesis in new words.", 2, "- ")
    say("Sum up: " + "; ".join(trim(p) for p, _ in points) + ".", 2, "- ")
    say("Final thought: why does this matter?", 2, "- ")
    print("\nTip: use the menu (three dots) > Share to save this plan.")


def peel_paragraph():
    print("\nLet's build a paragraph using PEEL (Point, Evidence, Explain, Link).")
    point = trim(ask("Point (your main idea): "))
    evidence = trim(ask("Evidence (a fact, quote or example): "))
    explain = trim(ask("Explain (why the evidence proves your point): "))
    link = trim(ask("Link (how it connects to the question): "))
    print("\n=== STARTER PARAGRAPH ===")
    say(f"{point}. For example, {evidence}. This shows that {explain}. "
        f"Therefore, {link}.")
    print()
    say("This is a rough frame. Reword it in your own voice and fix the grammar "
        "so it flows.")


def email_builder():
    print("\nLet's write a formal email.")
    to = trim(ask("Who is it to (name): ", "Sir or Madam"))
    subject = trim(ask("Subject (a few words): ", "Your subject here"))
    purpose = trim(ask("Why are you writing? (finish: 'I am writing to ...'): ",
                       "..."))
    details = ask("Main details (one or two sentences): ")
    request = trim(ask("What do you want them to do? (finish: 'Could you please ...'): ",
                       "..."))
    deadline = trim(ask("By when? (press Enter to skip): ", ""))
    sender = trim(ask("Your name: ", "[Your name]"))
    ask_line = f"Could you please {request}" + (f" by {deadline}" if deadline else "") + "?"
    print("\n=== YOUR EMAIL ===")
    print(f"Subject: {subject}\n")
    print(f"Dear {to},\n")
    say(f"I hope you are well. I am writing to {purpose}.")
    print()
    say(details)
    print()
    say(ask_line)
    print()
    say("Thank you for your time. I look forward to hearing from you.")
    print(f"\nKind regards,\n{sender}")
    print("\nTip: use the menu (three dots) > Share to save this email.")


def planner_menu():
    actions = {
        "1": ("Essay plan", essay_plan),
        "2": ("Build a paragraph (PEEL)", peel_paragraph),
        "3": ("Formal email", email_builder),
    }
    while True:
        print("\n--- PLANNER ---")
        for key, (label, _) in actions.items():
            print(f"{key}. {label}")
        print("0. Back")
        choice = input("Choose: ").strip()
        if choice == "0":
            return
        if choice in actions:
            actions[choice][1]()
        else:
            print("Please pick a number from the menu.")


# ---------- Writing quick reference ----------

WRITING_REFERENCE = [
    ("Apostrophes", [
        "Missing letters: don't = do not, it's = it is",
        "Belonging: Sam's book, the dog's bone",
        "Plural owners: the students' books",
        "NOT for plurals: apples, not apple's",
        "its (belongs to it) has NO apostrophe",
    ]),
    ("Commas", [
        "Items in a list: red, green, and blue",
        "After an opener: However, it rained.",
        "Before and/but/so joining two full sentences:",
        "   I was tired, but I kept going.",
        "Around extra info: Sam, my cousin, called.",
        "Don't join two sentences with only a comma.",
    ]),
    ("its / it's", [
        "it's = it is  or  it has",
        "its = belongs to it",
        "Test: say 'it is'. If it fits, use it's.",
    ]),
    ("their / there / they're", [
        "their = belongs to them (their car)",
        "there = a place or 'there is' (over there)",
        "they're = they are",
    ]),
    ("your / you're", [
        "your = belongs to you (your phone)",
        "you're = you are",
        "Test: say 'you are'. If it fits, use you're.",
    ]),
    ("then / than", [
        "than = comparing (taller than me)",
        "then = time or next (first this, then that)",
    ]),
    ("Paragraph (PEEL)", [
        "Point: say your main idea",
        "Evidence: give a fact, example or quote",
        "Explain: show why it proves your point",
        "Link: connect back to the question",
    ]),
    ("Essay structure", [
        "Introduction: hook, background, thesis",
        "Body paragraphs: one idea each (use PEEL)",
        "Conclusion: restate thesis, sum up, final thought",
    ]),
    ("Proofreading checklist", [
        "Read it out loud (you'll hear mistakes)",
        "Capital letters and full stops",
        "Its / it's, their / there, your / you're",
        "Spelling of names and tricky words",
        "Cut words like very, really, just",
        "Check every sentence makes sense alone",
    ]),
]


def writing_reference():
    while True:
        print("\n--- WRITING QUICK REFERENCE ---")
        for i, (title, _) in enumerate(WRITING_REFERENCE, 1):
            print(f"{i}. {title}")
        print("0. Back")
        choice = input("Choose: ").strip()
        if choice == "0":
            return
        if choice.isdigit() and 1 <= int(choice) <= len(WRITING_REFERENCE):
            title, body = WRITING_REFERENCE[int(choice) - 1]
            print(f"\n=== {title} ===")
            for line in body:
                say(line, 2)
        else:
            print("Please pick a number from the menu.")


# ---------- Writing menu ----------

def writing_menu():
    actions = {
        "1": ("Check my writing", check_writing),
        "2": ("Check one word's spelling", check_word),
        "3": ("Better words (replace overused ones)", better_words),
        "4": ("Linking words", linking_words),
        "5": ("Planner: essay, paragraph, email", planner_menu),
        "6": ("Writing quick reference", writing_reference),
    }
    while True:
        print("\n--- WRITING ---")
        for key, (label, _) in actions.items():
            print(f"{key}. {label}")
        print("0. Back")
        choice = input("Choose: ").strip()
        if choice == "0":
            return
        if choice in actions:
            try:
                actions[choice][1]()
            except (KeyboardInterrupt, EOFError):
                raise
            except Exception as err:
                print("\nSomething went wrong inside Omniscribe:", err)
        else:
            print("Please pick a number from the menu.")


# ---------------------------------------------------------------
# ASK ANYTHING (online AI using a free Groq key)
# ---------------------------------------------------------------

GROQ_BASE = os.environ.get("OMNISCRIBE_BASE_URL", "https://api.groq.com/openai/v1")
CONFIG_PATH = os.environ.get("OMNISCRIBE_CONFIG") or os.path.join(
    os.path.expanduser("~"), ".omniscribe_config.json")
DEFAULT_MODEL = "openai/gpt-oss-120b"
PREFERRED_MODELS = ("openai/gpt-oss-120b", "openai/gpt-oss-20b",
                    "llama-3.3-70b-versatile", "llama-3.1-8b-instant")
NOT_CHAT_MODELS = ("whisper", "tts", "guard", "embed", "orpheus", "playai")
SESSION = {}   # backup copy in case the phone won't let us save a file


class AskError(Exception):
    def __init__(self, kind, message=""):
        Exception.__init__(self, str(kind))
        self.kind = kind
        self.message = message


def load_config():
    data = {}
    try:
        with open(CONFIG_PATH, encoding="utf-8") as f:
            loaded = json.load(f)
        if isinstance(loaded, dict):
            data = loaded
    except Exception:
        pass
    data.update(SESSION)
    return data


def save_config(cfg):
    SESSION.update(cfg)
    try:
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(cfg, f)
        try:
            os.chmod(CONFIG_PATH, 0o600)
        except Exception:
            pass
        return True
    except Exception:
        return False


def mask_key(key):
    return key[:4] + "..." + key[-4:] if len(key) > 10 else "****"


def api_request(path, key, payload=None, timeout=40):
    url = GROQ_BASE.rstrip("/") + path
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(url, data=data,
                                 method="POST" if payload is not None else "GET")
    req.add_header("Authorization", "Bearer " + key)
    req.add_header("Content-Type", "application/json")
    req.add_header("User-Agent", "Omniscribe/0.9")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        detail = ""
        try:
            body = json.loads(err.read().decode("utf-8"))
            error = body.get("error", "")
            detail = error.get("message", "") if isinstance(error, dict) else str(error)
        except Exception:
            pass
        raise AskError(err.code, detail)
    except urllib.error.URLError as err:
        raise AskError("offline", str(err.reason))
    except (socket.timeout, TimeoutError):
        raise AskError("timeout")
    except ValueError:
        raise AskError("badreply")


def chat_model_ids(data):
    try:
        return sorted(m["id"] for m in data.get("data", [])
                      if not any(w in m["id"].lower() for w in NOT_CHAT_MODELS))
    except (KeyError, TypeError, AttributeError):
        return []


def pick_best_model(ids):
    for want in PREFERRED_MODELS:
        if want in ids:
            return want
    for name in ids:
        if "safeguard" not in name.lower():
            return name
    return ids[0] if ids else None


def auto_switch_model(cfg):
    """If the current model is gone, switch to one that exists."""
    try:
        ids = chat_model_ids(api_request("/models", cfg["key"]))
    except AskError:
        return False
    best = pick_best_model(ids)
    if best and best != cfg.get("model"):
        cfg["model"] = best
        save_config(cfg)
        print("Switched to the AI model:", best)
        return True
    return False


def show_ask_error(err):
    kind = err.kind
    if kind == "offline":
        say("I can't reach the internet. Check your Wi-Fi or mobile data, then try "
            "again. (Maths, Coding and Writing still work offline.)")
    elif kind == "timeout":
        say("That took too long. Try again in a moment.")
    elif kind == 401:
        say("Groq didn't accept your key. Use option 2 in this menu to enter it "
            "again, and make sure you copy the whole key.")
    elif kind == 403:
        say("Access was blocked (error 403). Check your key and that your Groq "
            "account is active.")
    elif kind == 404:
        say("That AI model isn't available (it may have been retired).")
    elif kind == 429:
        say("You've hit the free usage limit for now. Wait a minute and try again, "
            "or come back later today or tomorrow.")
    elif kind in (400, 413):
        say("The AI couldn't handle that. If the chat is long, type /new to start a "
            "new topic.")
    elif isinstance(kind, int) and kind >= 500:
        say("Groq is having trouble right now. Try again in a bit.")
    else:
        say("The AI didn't give an answer. Try again, or ask a shorter question.")
    if err.message and kind in (400, 404, 413):
        say("Details: " + textwrap.shorten(err.message, 150, placeholder="..."), 2)


def system_prompt():
    today = datetime.date.today().strftime("%A %d %B %Y")
    return ("You are Omniscribe, a friendly study buddy inside a phone app. "
            "Answer clearly and briefly in plain text (short paragraphs, no tables, "
            "no markdown headings). Explain things simply, like a good teacher. "
            f"Today's date is {today}. For anything that changes over time (who "
            "currently holds a title, prices, news, scores), say your information "
            "may be out of date and suggest checking a live source. If you are not "
            "sure, say so instead of guessing.")


def ask_ai(cfg, history, question):
    messages = [{"role": "system", "content": system_prompt()}]
    messages += history[-10:]
    messages.append({"role": "user", "content": question})
    model = cfg.get("model", DEFAULT_MODEL)
    payload = {"model": model, "messages": messages,
               "temperature": 0.5, "max_tokens": 800}
    if "gpt-oss" in model:
        payload["reasoning_effort"] = "low"   # keeps answers quick
        payload["max_tokens"] = 1500
    try:
        reply = api_request("/chat/completions", cfg["key"], payload)
    except AskError as err:
        if err.kind == 400 and "reasoning" in (err.message or "").lower():
            payload.pop("reasoning_effort", None)
            reply = api_request("/chat/completions", cfg["key"], payload)
        else:
            raise
    try:
        text = reply["choices"][0]["message"]["content"] or ""
    except (KeyError, IndexError, TypeError, AttributeError):
        raise AskError("badreply")
    text = re.sub(r"<think>.*?</think>", "", text, flags=re.S).strip()
    if not text:
        raise AskError("badreply")
    return text


def format_answer(text):
    """Tidy the AI's reply for a small text screen."""
    text = text.replace("\r", "")
    text = re.sub(r"\*\*(.+?)\*\*", r"\1", text)
    text = re.sub(r"(?m)^\s{0,3}#{1,6}\s*", "", text)
    text = re.sub(r"(?m)^(\s*)[*\u2022]\s+", r"\1- ", text)
    out = []
    in_code = False
    for line in text.split("\n"):
        if line.strip().startswith("```"):
            in_code = not in_code
            continue
        if in_code or line.startswith("    ") or len(line) <= WIDTH:
            out.append(line)
        else:
            lead = re.match(r"\s*(?:- |\d+[.)] )?", line).group(0)
            out.append(textwrap.fill(line, width=WIDTH,
                                     subsequent_indent=" " * len(lead)))
    return "\n".join(out).strip()


def key_help():
    print("\n--- HOW TO GET A FREE KEY ---")
    say("1. Open your phone's browser and go to console.groq.com/keys", 0)
    say("2. Sign up (an email is enough, no credit card).", 0)
    say("3. Tap Create API Key, give it any name, and copy the key. It starts "
        "with gsk_", 0)
    say("4. Come back here and paste it when Omniscribe asks.", 0)
    print()
    say("Privacy: your questions are sent to Groq's servers, so don't type "
        "passwords or private details. Keep your key secret: don't post it or "
        "screenshot it. Free limits can change, so check Groq's site.")


def setup_key():
    cfg = load_config()
    if cfg.get("key"):
        print("\nYou already have a key saved:", mask_key(cfg["key"]))
        print("Paste a new one to replace it, or press Enter to keep it.")
    else:
        key_help()
    key = input("\nPaste your key here (Enter to cancel): ").strip().strip("'\"")
    if not key:
        return bool(cfg.get("key"))
    if not key.startswith("gsk_"):
        say("That doesn't look like a Groq key (they start with gsk_). I'll still "
            "try it. If it fails, check you copied the whole key.")
    note_text = ""
    models_data = None
    try:
        models_data = api_request("/models", key)
    except AskError as err:
        if err.kind == 401:
            say("Groq says that key isn't valid. Nothing was saved. Copy the whole "
                "key and try again.")
            return False
        if err.kind in ("offline", "timeout"):
            note_text = "(I couldn't check the key because there's no connection.)"
    cfg["key"] = key
    best = pick_best_model(chat_model_ids(models_data)) if models_data else None
    cfg["model"] = best or cfg.get("model") or DEFAULT_MODEL
    saved = save_config(cfg)
    print("Key saved:", mask_key(key))
    print("AI model:", cfg["model"])
    if not saved:
        say("I couldn't write it to a file, so it will only be remembered until you "
            "close the app.")
    if note_text:
        say(note_text)
    return True


def choose_model(cfg):
    try:
        ids = chat_model_ids(api_request("/models", cfg["key"]))
    except AskError as err:
        show_ask_error(err)
        return False
    if not ids:
        print("Groq didn't list any models for your key.")
        return False
    print("\nAvailable AI models (current: " + cfg.get("model", DEFAULT_MODEL) + "):")
    for i, name in enumerate(ids, 1):
        print(f"{i}. {name}")
    choice = input("Pick a number (Enter to cancel): ").strip()
    if choice.isdigit() and 1 <= int(choice) <= len(ids):
        cfg["model"] = ids[int(choice) - 1]
        save_config(cfg)
        print("Now using:", cfg["model"])
        return True
    print("No change.")
    return False


def chat():
    cfg = load_config()
    if not cfg.get("key"):
        if not setup_key():
            return
        cfg = load_config()
    print("\n--- ASK ANYTHING ---")
    print("Type a question and press Enter.")
    print("Type /new for a new topic. Press Enter on an empty line to go back.")
    say("(Needs internet. AI answers can be wrong or out of date, so check "
        "important facts, especially things that change, like who is richest "
        "today.)")
    history = []
    while True:
        question = input("\nyou> ").strip()
        if not question:
            return
        if question.lower() in ("/new", "new"):
            history = []
            print("Starting a new topic.")
            continue
        print("Thinking...")
        answer = None
        for attempt in (1, 2):
            try:
                answer = ask_ai(cfg, history, question)
                break
            except AskError as err:
                if err.kind == 404 and attempt == 1 and auto_switch_model(cfg):
                    cfg = load_config()
                    print("Trying again...")
                    continue
                show_ask_error(err)
                if err.kind == 404:
                    if input("Pick an AI model yourself now? (y/n): ").strip().lower() == "y":
                        choose_model(cfg)
                        cfg = load_config()
                break
        if answer is None:
            continue
        history.append({"role": "user", "content": question})
        history.append({"role": "assistant", "content": answer})
        history = history[-12:]
        print("\nAI:")
        print(format_answer(answer))


def ask_menu():
    actions = {
        "1": ("Ask a question", chat),
        "2": ("Enter or change my free Groq key", setup_key),
        "3": ("Change the AI model", lambda: choose_model(load_config())
              if load_config().get("key") else print("Add your key first (option 2).")),
        "4": ("How to get a free key", key_help),
    }
    while True:
        print("\n--- ASK ANYTHING (needs internet) ---")
        for key, (label, _) in actions.items():
            print(f"{key}. {label}")
        print("0. Back")
        choice = input("Choose: ").strip()
        if choice == "0":
            return
        if choice in actions:
            try:
                actions[choice][1]()
            except (KeyboardInterrupt, EOFError):
                raise
            except Exception as err:
                print("\nSomething went wrong inside Omniscribe:", err)
        else:
            print("Please pick a number from the menu.")


# ---------------------------------------------------------------
# Menus
# ---------------------------------------------------------------

def show_examples():
    print("\n--- EXAMPLES TO TRY ---")
    print("1. Calculate / Solve")
    print("   5×5      12÷5      (3+4)^2")
    print("   2x+3=11      x^2=49      x^2-5x+6=0")
    print("   x^3-6x^2+11x-6=0      2^x=8")
    print("   x+y=10, x-y=2   (two equations)")
    print("2. Simplify / expand / factor")
    print("   (x+2)(x+3)      x^2-9")
    print("3. Derivative")
    print("   3x^2+5x      sin(x)      x*sin(x)")
    print("4. Integral")
    print("   2x+1      x^2      1/x")
    print("   (add limits like 0 and 3 for a definite integral)")
    print("\n" + TIPS)


def maths_menu():
    actions = {
        "1": ("Calculate / Solve", solve_or_calculate),
        "2": ("Simplify / expand / factor", simplify_expression),
        "3": ("Derivative", derivative),
        "4": ("Integral", integral),
        "5": ("Examples", show_examples),
    }
    while True:
        print("\n--- MATHS ---")
        for key, (label, _) in actions.items():
            print(f"{key}. {label}")
        print("0. Back")
        choice = input("Choose: ").strip()
        if choice == "0":
            return
        if choice in actions:
            try:
                actions[choice][1]()
            except (KeyboardInterrupt, EOFError):
                raise
            except Exception:
                print("\nSorry, I couldn't read that.")
                print(TIPS)
        else:
            print("Please pick a number from the menu.")


def main():
    print("=" * 30)
    print("   OMNISCRIBE AI  (v0.9)")
    print("   Your offline study buddy")
    print("=" * 30)
    while True:
        print("\n--- MAIN MENU ---")
        print("1. Maths")
        print("2. Coding")
        print("3. Writing")
        print("4. Ask anything  (needs internet)")
        print("0. Quit")
        choice = input("Choose: ").strip()
        if choice == "1":
            maths_menu()
        elif choice == "2":
            coding_menu()
        elif choice == "3":
            writing_menu()
        elif choice == "4":
            ask_menu()
        elif choice == "0":
            print("Good luck with your studying!")
            break
        else:
            print("Please pick a number from the menu.")


if __name__ == "__main__":
    try:
        main()
    except (KeyboardInterrupt, EOFError):
        print("\nGoodbye!")
