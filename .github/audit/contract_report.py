"""Shared contract-report format and validation for downloaded baselines.

A recognized format must satisfy its schema. Other positive format versions are
left intact so the comparison can report them as incomparable, not malformed.
"""
import json
import re

FORMAT = 4

_DECLARATION_KINDS = {
    "axiom", "definition", "theorem", "opaque", "quotient", "inductive",
    "constructor", "recursor",
}


def _object(value, location):
    if not isinstance(value, dict) or any(not isinstance(key, str) for key in value):
        raise ValueError(f"{location} must be an object with string keys")


def _strings(value, location):
    if not isinstance(value, list) or any(not isinstance(item, str) for item in value):
        raise ValueError(f"{location} must be an array of strings")


def _digest(value, location):
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{64}", value):
        raise ValueError(f"{location} must be a SHA-256 hex digest")


def _row(fields):
    def validate(value, location):
        _object(value, location)
        if value.keys() != fields.keys():
            raise ValueError(f"{location} must have fields {', '.join(fields)}")
        for name, field in fields.items():
            field(value[name], f"{location}.{name}")
    return validate


def _array(item):
    def validate(value, location):
        if not isinstance(value, list):
            raise ValueError(f"{location} must be an array")
        for index, entry in enumerate(value):
            item(entry, f"{location}[{index}]")
    return validate


def _check(predicate, description):
    def validate(value, location):
        if not predicate(value):
            raise ValueError(f"{location} must be {description}")
    return validate


_string = _check(lambda value: isinstance(value, str), "a string")
_optional_string = _check(lambda value: value is None or isinstance(value, str), "a string or null")
_bool = _check(lambda value: type(value) is bool, "a boolean")
_nat = _check(lambda value: type(value) is int and value >= 0, "a nonnegative integer")


def _tagged(cases):
    def validate(value, location):
        _object(value, location)
        tag = value.get("kind")
        if not isinstance(tag, str) or tag not in cases:
            raise ValueError(f"{location}.kind must be one of {', '.join(cases)}")
        _row({"kind": _string, **cases[tag]})(value, location)
    return validate


def _scoped(value):
    return _row({"scope": _optional_string, "value": value})


_simp = _tagged({
    "theorem": {"origin": _string, "priority": _nat, "post": _bool, "permutation": _bool,
                "reflexive": _bool, "backward_reflexive": _bool},
    "unfold": {"name": _string},
    "equations": {"name": _string, "equations": _strings},
})
_reducibility = _row({
    "name": _string,
    "status": _check(lambda value: value in ("[reducible]", "[irreducible]", "[semireducible]",
                                            "[implicit_reducible]", "[instance_reducible]"),
                     "a Lean reducibility attribute"),
})
_syntax = _tagged({
    "token": {"token": _string},
    "syntax": {"name": _string},
    "category": {"name": _string, "declaration": _string, "leading_identifiers": _string},
    "parser": {"category": _string, "declaration": _string, "priority": _nat},
})
_EXPORT_FIELDS = {
    "imports": _row({"module": _string, "importAll": _bool, "isExported": _bool, "isMeta": _bool}),
    "aliases": _row({"name": _string, "target": _string}),
    "instances": _scoped(_row({
        "name": _optional_string, "priority": _nat, "argument_order": _array(_nat),
        "attribute_kind": _check(lambda value: value in ("global", "local", "scoped"),
                                 "global, local or scoped"),
    })),
    "simp_sets": _row({"attribute": _string, "entries": _array(_scoped(_simp))}),
    "reducibility": _reducibility,
    "reducibility_overrides": _scoped(_reducibility),
    "syntax": _scoped(_syntax),
}


def validate_report(report):
    """Raise ValueError for malformed reports, preserving unknown valid versions."""
    _object(report, "report")
    version = report.get("format")
    if type(version) is not int or version <= 0:
        raise ValueError("report.format must be a positive integer")
    if version != FORMAT:
        return
    if not isinstance(report.get("lean_toolchain"), str) or not report["lean_toolchain"]:
        raise ValueError("report.lean_toolchain must be a nonempty string")
    if report.get("coverage") not in ("complete", "selected"):
        raise ValueError("report.coverage must be complete or selected")
    _object(report.get("modules"), "report.modules")
    if not report["modules"]:
        raise ValueError("report.modules must contain audited components")
    for name, module in report["modules"].items():
        location = f"module {name!r}"
        _object(module, location)
        for field, validate in _EXPORT_FIELDS.items():
            _array(validate)(module.get(field), f"{location}.{field}")
        _object(module.get("declarations"), f"{location}.declarations")
        for name, declaration in module["declarations"].items():
            location = f"declaration {name!r}"
            _object(declaration, location)
            if "type_text" in declaration:
                _string(declaration["type_text"], f"{location}.type_text")
            kind = declaration.get("kind")
            if not isinstance(kind, str) or kind not in _DECLARATION_KINDS:
                raise ValueError(f"{location}.kind is not a recognized declaration kind")
            for field in ("unsafe", "partial", "exposed_body"):
                if type(declaration.get(field)) is not bool:
                    raise ValueError(f"{location}.{field} must be a boolean")
            for field in ("universes", "axioms", "private_type_dependencies"):
                _strings(declaration.get(field), f"{location}.{field}")
            _digest(declaration.get("type_sha256"), f"{location}.type_sha256")
            if "exposed_definition_sha256" not in declaration:
                raise ValueError(f"{location}.exposed_definition_sha256 is missing")
            body = declaration["exposed_definition_sha256"]
            if body is not None:
                _digest(body, f"{location}.exposed_definition_sha256")


def parse_report(content):
    """Decode JSON and validate the fields supported by its format version."""
    report = json.loads(content)
    validate_report(report)
    return report
