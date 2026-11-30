# Security

This package is Lean code with no network access and no secrets. The security risk is a proof that Lean accepts but that does not prove what it claims. Examples are a hidden axiom, a `native_decide` outside `manifests/native.yaml`, or a statement that does not mean what the exercise says.

If you find such a problem, open an issue in [tamnd/taocp](https://github.com/tamnd/taocp/issues) with the label `gap`. If the problem is in a workflow or in a dependency, use the private reporting of GitHub security advisories of this repository.
