const requested = location.hash.slice(1);
const destination = /^(buy|network)$/.test(requested) ? requested
  : /^(payments|swap|market|interchain|recursion|inference|authority|recover)(\/[a-z0-9-]+)?$/.test(requested)
  ? "protocol/" + requested : "protocol";
location.replace("/#" + destination);
